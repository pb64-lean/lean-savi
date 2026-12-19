import Lean

/-!
# Axiom check

A command that checks a theorem inventory against imported modules. Each
module prefix must match an import. The inventory must contain every public
theorem of those modules exactly once and contain only those theorems. Their
axioms must be among `propext`, `Classical.choice` and `Quot.sound`. The
command runs while the test executable is compiled, so a violation fails
the build of the test target.

A public theorem is a constant of theorem kind declared in one of the checked
modules whose name is neither internal (a component starting with `_`,
including the names of private declarations) nor one the toolchain generates
next to a definition: equation lemmas, injectivity lemmas, `sizeOf` lemmas,
constructor-index lemmas, congruence lemmas, the unfolding equations of the
course-of-values recursors of an inductive type (`brecOn.eq`, `brecOn_N.eq`)
and the auxiliary proofs of compiled matches and derived instances.
Projections of `Prop`-valued structure fields are theorems and are public,
and so is the course-of-values recursor `brecOn` of an inductive
proposition.
-/

namespace Test.AxiomCheck

open Lean Elab Command

/-- The axioms a public theorem may depend on, and no other. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Last components of names the toolchain generates next to a definition. -/
def generatedComponents : List String :=
  ["injEq", "inj", "sizeOf_spec", "ofNat_ctorIdx", "ctorIdx_ofNat", "toCtorIdx",
   "congr_simp", "eq_def", "eq_unfold", "noConfusionType", "noConfusion", "induct",
   "mutual_induct", "fun_cases"]

/-- Recognizes the reserved components and the numbered forms `eq_N`,
`proof_N`, `match_N`, `simp_N` and `spec_N`. -/
def isGeneratedComponent (s : String) : Bool :=
  generatedComponents.contains s ||
    ["eq_", "proof_", "match_", "simp_", "spec_"].any fun p =>
      p.isPrefixOf s && (s.drop p.length).all Char.isDigit && s.length > p.length

/-- Recognizes the unfolding equation `brecOn.eq` or `brecOn_N.eq` of a
course-of-values recursor. The recursor itself is not recognized: that of an
inductive proposition is a theorem. -/
def isRecursorEquation : Name → Bool
  | .str (.str _ r) "eq" =>
    r == "brecOn" ||
      ("brecOn_".isPrefixOf r && (r.drop "brecOn_".length).all Char.isDigit &&
        r.length > "brecOn_".length)
  | _ => false

/-- Whether any component of the name marks it as generated. -/
def isGenerated : Name → Bool
  | .anonymous => false
  | .str p s => isGeneratedComponent s || isRecursorEquation (.str p s) || isGenerated p
  | .num _ _ => true

/-- Whether a checked module name lies under one of the given prefixes. -/
def underPrefix (prefixes : List Name) (module : Name) : Bool :=
  prefixes.any fun p => p.isPrefixOf module

/-- The public theorems of the modules under the prefixes, in module order. -/
def publicTheorems (env : Environment) (prefixes : List Name) : Array Name := Id.run do
  let mut out := #[]
  let header := env.header
  for idx in [0:header.moduleNames.size] do
    let module := header.moduleNames[idx]!
    unless underPrefix prefixes module do continue
    for n in header.moduleData[idx]!.constNames do
      if n.isInternal || isGenerated n || n.hasMacroScopes then continue
      match env.find? n with
      | some (.thmInfo _) => out := out.push n
      | _ => pure ()
  return out

/-- `axiom_check "Savi.Core" theorems [Savi.clip_abs_le, ...]` -/
syntax "axiom_check " str,+ " theorems " "[" ident,* "]" : command

elab_rules : command
  | `(axiom_check $mods,* theorems [$names,*]) => do
    let env ← getEnv
    let prefixes : List Name := (mods.getElems.map fun s => s.getString.toName).toList
    for p in prefixes do
      unless env.header.moduleNames.any p.isPrefixOf do
        throwError "axiom check: module prefix {p} matches no imported module"
    let listed : Array Name := names.getElems.map fun i => i.getId
    let checked := publicTheorems env prefixes
    if checked.isEmpty then
      throwError "axiom check: no public theorem found under {prefixes}"
    let mut problems : Array MessageData := #[]
    let checkedSet := NameSet.ofList checked.toList
    let mut seen : NameSet := {}
    for n in listed do
      if seen.contains n then
        problems := problems.push m!"theorem {n} is enumerated more than once"
        continue
      seen := seen.insert n
      match env.find? n with
      | none => problems := problems.push m!"enumerated name {n} does not exist"
      | some (.thmInfo _) =>
        unless checkedSet.contains n do
          problems := problems.push m!"{n} is outside the checked public theorems"
      | some _ => problems := problems.push m!"enumerated name {n} is not a theorem"
    for n in checked do
      unless seen.contains n do
        problems := problems.push m!"public theorem {n} is not enumerated"
    for n in listed do
      if env.contains n then
        let axioms ← collectAxioms n
        let outside := axioms.filter fun a => !allowed.contains a
        unless outside.isEmpty do
          problems := problems.push m!"{n} depends on axioms outside the allowed set: {outside}"
        logInfo m!"{n}: {axioms.toList}"
    unless problems.isEmpty do
      throwError "axiom check failed:\n{MessageData.joinSep problems.toList "\n"}"
    logInfo m!"axiom check: {listed.size} theorems enumerated, {checked.size} public theorems found"

end Test.AxiomCheck
