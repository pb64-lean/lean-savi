import Lean

/-!
# Axiom check

A command that enumerates the public theorems of a set of modules by name and
fails elaboration unless every enumerated theorem exists, is a theorem, and
depends on no axiom outside `propext`, `Classical.choice` and `Quot.sound`,
and unless every public theorem of those modules is enumerated. The command
runs while the test executable is compiled, so a violation fails the build of
the test target; the executable itself only reports that the check ran.

A public theorem is a constant of theorem kind declared in one of the checked
modules whose name is neither internal (a component starting with `_`,
including the names of private declarations) nor one the toolchain generates
next to a definition: equation lemmas, injectivity lemmas, `sizeOf` lemmas,
constructor-index lemmas, congruence lemmas and the auxiliary proofs of
compiled matches and derived instances. Projections of `Prop`-valued
structure fields are theorems and are public.
-/

namespace Test.AxiomCheck

open Lean Elab Command

/-- The axioms a public theorem may depend on, and no other. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Last components of names the toolchain generates next to a definition. -/
def generatedComponents : List String :=
  ["injEq", "inj", "sizeOf_spec", "ofNat_ctorIdx", "ctorIdx_ofNat", "toCtorIdx",
   "congr_simp", "eq_def", "eq_unfold", "noConfusionType", "noConfusion", "induct",
   "mutual_induct", "fun_cases", "eq_iff"]

/-- Whether a name component is one the toolchain generates: `eq_N`, `proof_N`,
`match_N`, `simp_N`, `eq_N` numbered forms and the fixed list above. -/
def isGeneratedComponent (s : String) : Bool :=
  generatedComponents.contains s ||
    ["eq_", "proof_", "match_", "simp_", "spec_"].any fun p =>
      p.isPrefixOf s && (s.drop p.length).all Char.isDigit && s.length > p.length

/-- Whether any component of the name marks it as generated. -/
def isGenerated : Name → Bool
  | .anonymous => false
  | .str p s => isGeneratedComponent s || isGenerated p
  | .num p _ => true || isGenerated p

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
    let listed : Array Name := names.getElems.map fun i => i.getId
    let checked := publicTheorems env prefixes
    if checked.isEmpty then
      throwError "axiom check: no public theorem found under {prefixes}; are the modules imported?"
    let mut problems : Array MessageData := #[]
    for n in listed do
      match env.find? n with
      | none => problems := problems.push m!"enumerated name {n} does not exist"
      | some (.thmInfo _) => pure ()
      | some _ => problems := problems.push m!"enumerated name {n} is not a theorem"
    for n in checked do
      unless listed.contains n do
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
