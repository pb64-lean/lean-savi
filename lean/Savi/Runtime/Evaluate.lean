import Savi.Core.Evidence
import Savi.Spec.Evaluate
import Savi.Runtime.Store
import Savi.Runtime.Digest

/-!
# Evaluation and the cache

The wealth of every stake component after an accepted prefix under the
study's stake rules, the evidence of stored components, the continuation of
stored components over further admissions, and the digest-keyed cache: a
stored evaluation whose length and digest match the prefix it claims is
continued, and one that does not is rebuilt by replay. Stake rules are per
component, the stake of a step being the rule applied to the accepted prefix
before it; a constant grid's rules are constant.
-/

namespace Savi

/-- The wealth of every stake component after the accepted prefix `pre`
under one stake rule per component. -/
def StudySpec.evaluate (s : StudySpec) (rules : List (List Input → Rat)) (pre : List Input) :
    List Rat :=
  rules.map fun rule => s.componentWealthWith rule pre

/-- The evidence of stored components: their mean. -/
def evidenceOf (components : List Rat) : Rat := components.sum / components.length

/-- There is one component wealth per stake rule. -/
theorem StudySpec.length_evaluate (s : StudySpec) (rules : List (List Input → Rat))
    (pre : List Input) : (s.evaluate rules pre).length = rules.length :=
  List.length_map _

/-- The evidence of the component wealths is the evidence under the
rules. -/
theorem evidenceOf_evaluate (s : StudySpec) (rules : List (List Input → Rat)) (pre : List Input) :
    evidenceOf (s.evaluate rules pre) = s.evidenceWith rules pre := by
  unfold evidenceOf StudySpec.evaluate StudySpec.evidenceWith Savi.evidenceWith
    StudySpec.componentWealthWith
  rw [List.length_map]

/-- The factor by which a component's wealth after `pre` grows over `rest`:
the product over `rest` of each unit's e-factor at the rule's stake for the
accepted prefix before it. -/
def continueWealth (s : StudySpec) (rule : List Input → Rat) (pre : List Input) :
    List Input → Rat
  | [] => 1
  | x :: rest => s.efactor (rule pre) x * continueWealth s rule (pre ++ [x]) rest

/-- A component's wealth after `pre ++ rest` is its wealth after `pre` times
its growth over `rest`. -/
theorem StudySpec.componentWealthWith_continue (s : StudySpec) (rule : List Input → Rat)
    (pre rest : List Input) :
    s.componentWealthWith rule (pre ++ rest) =
      s.componentWealthWith rule pre * continueWealth s rule pre rest := by
  induction rest generalizing pre with
  | nil => simp [continueWealth, Rat.mul_one]
  | cons x rest ih =>
    rw [continueWealth, ← Rat.mul_assoc, ← StudySpec.componentWealthWith_append, ← ih,
      List.append_assoc, List.singleton_append]

/-- Stored components, computed after `pre`, continued over `rest`. -/
def foldFrom (s : StudySpec) (rules : List (List Input → Rat)) (components : List Rat)
    (pre rest : List Input) : List Rat :=
  List.zipWith (fun rule w => w * continueWealth s rule pre rest) rules components

/-- Stored components with one per rule, continued over nothing, are
themselves. -/
theorem foldFrom_nil (s : StudySpec) (rules : List (List Input → Rat)) (components : List Rat)
    (pre : List Input) (hn : components.length = rules.length) :
    foldFrom s rules components pre [] = components := by
  unfold foldFrom
  induction rules generalizing components with
  | nil =>
    cases components with
    | nil => rfl
    | cons _ _ => cases hn
  | cons rule rules ih =>
    cases components with
    | nil => cases hn
    | cons w ws =>
      rw [List.zipWith_cons_cons, ih ws (by simpa using hn)]
      simp [continueWealth, Rat.mul_one]

/-- Continuing the component wealths after `pre` over `rest` gives the
component wealths after `pre ++ rest`. -/
theorem foldFrom_evaluate (s : StudySpec) (rules : List (List Input → Rat)) (pre rest : List Input) :
    foldFrom s rules (s.evaluate rules pre) pre rest = s.evaluate rules (pre ++ rest) := by
  unfold foldFrom StudySpec.evaluate
  induction rules with
  | nil => rfl
  | cons rule rules ih =>
    rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, ih,
      StudySpec.componentWealthWith_continue]

/-- What an evaluation row remembers about the accepted prefix it was
computed on: its length, its digest and the component wealths. -/
structure Cache where
  /-- The length of the prefix. -/
  prefixLength : Nat
  /-- The digest of the prefix. -/
  prefixDigest : Digest
  /-- The component wealths after the prefix. -/
  components : List Rat
deriving DecidableEq, Repr

/-- The cache entry of a stored evaluation. -/
def Evaluation.cache (e : Evaluation) : Cache := ⟨e.prefixLength, e.prefixDigest, e.components⟩

/-- Whether this entry covers the indicated initial segment with one component per rule. -/
abbrev Cache.matches (c : Cache) (pre : List Input) (count : Nat) : Prop :=
  c.prefixLength ≤ pre.length ∧ c.prefixDigest = digest (pre.take c.prefixLength) ∧
    c.components.length = count

/-- The component wealths after `pre` through a cache entry: continued from
the entry when it claims a prefix of `pre` by length and digest with one
component per rule, and rebuilt from scratch otherwise. -/
def evaluateWith (c : Cache) (s : StudySpec) (rules : List (List Input → Rat)) (pre : List Input) :
    List Rat :=
  if c.matches pre rules.length then
    foldFrom s rules c.components (pre.take c.prefixLength) (pre.drop c.prefixLength)
  else s.evaluate rules pre

/-- Replays the registered grid's constant rules over the given inputs. -/
def StudySpec.evaluateGrid (s : StudySpec) (pre : List Input) : List Rat :=
  s.evaluate s.stakes.rules pre

private def gridProducts (s : StudySpec) (pre : List Input) : List Rat :=
  s.stakes.components.map fun stake => s.componentWealth stake pre

/-- Replaying the registered grid equals computing one product per constant stake. -/
@[csimp] private theorem evaluateGrid_eq_gridProducts : StudySpec.evaluateGrid = gridProducts := by
  funext s pre
  simp [StudySpec.evaluateGrid, StudySpec.evaluate, StakePolicy.rules, List.map_map,
    Function.comp_def, StudySpec.componentWealthWith, componentWealthWith_const, gridProducts,
    StudySpec.componentWealth]

/-- Growth over the suffix under a constant rule depends only on the stake and suffix. -/
private theorem continueWealth_const (s : StudySpec) (stake : Rat) (pre rest : List Input) :
    continueWealth s (fun _ => stake) pre rest = s.componentWealth stake rest := by
  induction rest generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [continueWealth, ih]
    rfl

private def foldGrid (s : StudySpec) (components : List Rat) (pre rest : List Input) : List Rat :=
  foldFrom s s.stakes.rules components pre rest

private def gridProductsFrom (s : StudySpec) (components : List Rat) (_pre rest : List Input) :
    List Rat :=
  List.zipWith (fun stake wealth => wealth * s.componentWealth stake rest) s.stakes.components components

/-- Continuing the grid multiplies each stored wealth by its stake’s product over the suffix. -/
@[csimp] private theorem foldGrid_eq_gridProductsFrom : foldGrid = gridProductsFrom := by
  funext s components pre rest
  simp only [foldGrid, foldFrom, StakePolicy.rules, List.zipWith_map_left, continueWealth_const,
    gridProductsFrom]

/-- Computes wealth from a matching cache entry or by replay. A constant grid uses its
registered stakes directly. A predictable policy uses the supplied host rules. -/
def StudySpec.wealthFrom (s : StudySpec) (rules : List (List Input → Rat))
    (latest : Option Evaluation) (pre : List Input) : List Rat :=
  match s.stakes with
  | .constantGrid _ =>
    match latest with
    | some l =>
      if l.cache.matches pre s.stakes.components.length then
        foldGrid s l.components (pre.take l.prefixLength) (pre.drop l.prefixLength)
      else s.evaluateGrid pre
    | none => s.evaluateGrid pre
  | .predictable _ _ =>
    match latest with
    | some l => evaluateWith l.cache s rules pre
    | none => s.evaluate rules pre

/-- A cache entry whose length is at most the prefix length, whose digest is
the digest of the prefix of that length, and which has one component per
rule, is continued from its components over the rest of the prefix: the
cached path is taken, whatever the components are. -/
theorem evaluateWith_eq_foldFrom (c : Cache) (s : StudySpec) (rules : List (List Input → Rat))
    (pre : List Input) (hl : c.prefixLength ≤ pre.length)
    (hd : c.prefixDigest = digest (pre.take c.prefixLength))
    (hn : c.components.length = rules.length) :
    evaluateWith c s rules pre =
      foldFrom s rules c.components (pre.take c.prefixLength) (pre.drop c.prefixLength) := by
  unfold evaluateWith
  rw [ite_eq_left ⟨hl, hd, hn⟩]

/-- A cache entry whose length is at most the prefix length, whose digest is
the digest of the prefix of that length, and whose components are the
component wealths after that prefix, gives the component wealths after the
whole prefix. -/
theorem evaluateWith_eq_of_sound (c : Cache) (s : StudySpec) (rules : List (List Input → Rat))
    (pre : List Input) (hl : c.prefixLength ≤ pre.length)
    (hd : c.prefixDigest = digest (pre.take c.prefixLength))
    (hc : c.components = s.evaluate rules (pre.take c.prefixLength)) :
    evaluateWith c s rules pre = s.evaluate rules pre := by
  unfold evaluateWith
  rw [ite_eq_left ⟨hl, hd, by rw [hc, StudySpec.length_evaluate]⟩, hc, foldFrom_evaluate,
    List.take_append_drop]

/-- A cache entry whose length and digest are those of the prefix, with one
component per rule, is used: `evaluateWith` returns its components as they
are, whatever they are; and when its components are the component wealths
after the prefix, `evaluateWith` gives those component wealths. The second
conjunct alone holds on both branches of `evaluateWith` under its
hypothesis, so the length and digest hypotheses are what the first conjunct
needs. -/
theorem evaluate_cache_eq (s : StudySpec) (rules : List (List Input → Rat)) (c : Cache)
    (pre : List Input) (hl : c.prefixLength = pre.length) (hd : c.prefixDigest = digest pre)
    (hn : c.components.length = rules.length) :
    evaluateWith c s rules pre = c.components ∧
      (c.components = s.evaluate rules pre → evaluateWith c s rules pre = s.evaluate rules pre) := by
  have hcached : evaluateWith c s rules pre = c.components := by
    rw [evaluateWith_eq_foldFrom c s rules pre (hl ▸ Nat.le_refl _)
      (by rw [hl, List.take_length]; exact hd) hn, hl, List.take_length, List.drop_length,
      foldFrom_nil _ _ _ _ hn]
  exact ⟨hcached, fun hc => hcached.trans hc⟩

/-- A stored evaluation continued over `rest` when its length and digest are
those of the drained prefix `pre` and it has one component per rule; the
whole of `pre ++ rest` replayed from scratch otherwise. -/
def continueFrom (s : StudySpec) (rules : List (List Input → Rat)) (e : Evaluation)
    (pre rest : List Input) : List Rat :=
  if e.prefixLength = pre.length ∧ e.prefixDigest = digest pre ∧
      e.components.length = rules.length then
    foldFrom s rules e.components pre rest
  else s.evaluate rules (pre ++ rest)

/-- A stored evaluation whose length and digest are those of the drained
prefix, and which has one component per rule, is continued from its
components over `rest`: the cached path is taken, whatever the components
are. -/
theorem continueFrom_eq_foldFrom (s : StudySpec) (rules : List (List Input → Rat))
    (e : Evaluation) (pre rest : List Input) (hl : e.prefixLength = pre.length)
    (hd : e.prefixDigest = digest pre) (hn : e.components.length = rules.length) :
    continueFrom s rules e pre rest = foldFrom s rules e.components pre rest := by
  unfold continueFrom
  rw [ite_eq_left ⟨hl, hd, hn⟩]

/-- A stored evaluation whose length and digest are those of the drained
prefix, with one component per rule, is continued: `continueFrom` gives its
components continued over `rest`, whatever they are; and when its
components are the component wealths after `pre`, `continueFrom` gives the
component wealths after `pre ++ rest`. The second conjunct alone holds on
both branches of `continueFrom` under its hypothesis, so the length and
digest hypotheses are what the first conjunct needs. -/
theorem resume_eq (s : StudySpec) (rules : List (List Input → Rat)) (e : Evaluation)
    (pre rest : List Input) (hl : e.prefixLength = pre.length) (hd : e.prefixDigest = digest pre)
    (hn : e.components.length = rules.length) :
    continueFrom s rules e pre rest = foldFrom s rules e.components pre rest ∧
      (e.components = s.evaluate rules pre →
        continueFrom s rules e pre rest = s.evaluate rules (pre ++ rest)) := by
  have hcached := continueFrom_eq_foldFrom s rules e pre rest hl hd hn
  exact ⟨hcached, fun hc => by rw [hcached, hc, foldFrom_evaluate]⟩

end Savi
