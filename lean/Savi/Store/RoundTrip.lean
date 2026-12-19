import Savi.Runtime.Invariant
import Savi.Store.Postgres

/-! # Selected rows from insertion parameters -/

namespace Savi.Store

open SaviDb.Queries

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem ratOf_pair (t c : String) (q : Rat) :
    ratOf t c (Codec.ratToPair q).1 (Codec.ratToPair q).2 = .ok q := by
  unfold ratOf
  rw [Codec.ratOfPair_ratToPair]

private theorem digestOf_bytes (t c : String) (d : Digest) :
    digestOf t c d.bytes = .ok d := by
  unfold digestOf
  rw [Digest.ofByteArray?_bytes]

private theorem int64_ok {t c : String} {n : Nat} {i : Int64} (h : int64Of t c n = .ok i) :
    compare (0 : Int64) i ≠ .gt ∧ natOf t c i = .ok n := by
  unfold int64Of Codec.int64OfNat? at h
  by_cases hn : n < 2 ^ 63
  · rw [ite_eq_left hn] at h
    cases h
    constructor
    · rw [Pgx.Constraint.SourceEvaluation.int64_compare, Int64.toInt_ofNat_of_lt hn]
      simp [Int.compare_ne_gt]
    · unfold natOf
      rw [Codec.natOfInt64?_ofNat hn]
  · rw [ite_eq_right hn] at h
    cases h

private theorem map_arm (a : Option Arm) : (a.map Arm.toDb).map Arm.ofDb = a := by
  cases a <;> simp [Arm.ofDb_toDb]

/-- A successful enrollment insertion yields a valid row decoding to the enrollment. -/
theorem enrollmentOfRow_enrollmentParams {id : StudyId} {e : Enrollment}
    {p : InsertEnrollment.Params} (h : enrollmentParams id e = .ok p) :
    ∃ r : SelectEnrollments.Row, r.val = ⟨p.ordinal, p.unitId, p.ticket, p.selected, p.arm,
      p.propensityNumerator, p.propensityDenominator⟩ ∧ enrollmentOfRow r = .ok e := by
  simp only [enrollmentParams, bind_ok] at h
  obtain ⟨i, hi, hp⟩ := h
  have he : p = ⟨id.value, i, e.unit.value, e.ticket.toInt64, e.selected, e.arm.map Arm.toDb,
      (e.propensity.map Codec.ratToPair).map Prod.fst,
      (e.propensity.map Codec.ratToPair).map Prod.snd⟩ := by
    split at hp
    · obtain ⟨_, _, hp⟩ := bind_ok.mp hp
      cases hp
      rfl
    · cases hp
      rfl
  subst p
  obtain ⟨hord, hnat⟩ := int64_ok hi
  refine ⟨⟨_, (SelectEnrollments.specializedPred_iff_validPred _).mp ?_⟩, rfl, ?_⟩
  · have ht := e.ticket.lt
    refine ⟨?_, bne_iff_ne.mpr hord, rfl⟩
    simp [SelectEnrollments.integerRange0,
      Pgx.Constraint.IntegerRange.HoldsValue,
      Pgx.Constraint.IntegerRange.lowerPasses, Pgx.Constraint.IntegerRange.upperPasses,
      Ticket.toInt64, Pgx.Constraint.SourceEvaluation.int64_compare,
      Int64.toInt_ofNat_of_lt (Nat.lt_trans ht (by decide)), Int.compare_ne_gt, Int.compare_eq_lt]
    omega
  · cases e
    rename_i prop
    cases prop <;>
      simp only [enrollmentOfRow, hnat, Ticket.ofInt64?_toInt64, map_arm, Option.map_none,
        Option.map_some, ratOf_pair] <;> rfl

/-- The score columns decode to the original score. -/
theorem scoreOfRow_scoreParams (id : StudyId) (s : Score) :
    let p := scoreParams id s
    scoreOfRow ⟨⟨p.unitId, p.arm, p.valueNumerator, p.valueDenominator, p.clipped⟩,
      (SelectScores.specializedPred_iff_validPred _).mp trivial⟩ = .ok s := by
  simp only [scoreOfRow, scoreParams, ratOf_pair, map_arm]
  rfl

/-- A successful admission insertion yields a valid row decoding to the admission. -/
theorem admissionOfRow_admissionParams {id : StudyId} {a : Admission} {p : InsertAdmission.Params}
    (h : admissionParams id a = .ok p) :
    ∃ r : SelectAdmissions.Row, r.val = ⟨p.position, p.unitId⟩ ∧ admissionOfRow r = .ok a := by
  obtain ⟨i, hi, hp⟩ := bind_ok.mp h
  cases hp
  obtain ⟨hpos, hnat⟩ := int64_ok hi
  refine ⟨⟨_, (SelectAdmissions.specializedPred_iff_validPred _).mp ?_⟩, rfl, ?_⟩
  · exact ⟨bne_iff_ne.mpr hpos, rfl⟩
  · simp only [admissionOfRow, hnat]
    rfl

/-- The exclusion columns decode to the original exclusion. -/
theorem exclusionOfRow_exclusionParams (id : StudyId) (x : Exclusion) :
    let p := exclusionParams id x
    exclusionOfRow ⟨⟨p.unitId, p.rule⟩,
      (SelectExclusions.specializedPred_iff_validPred _).mp trivial⟩ = x := rfl

/-- The budget columns decode to the original budget. -/
theorem budgetOf_budgetParams (b : ErrorBudget) :
    let p := budgetParams b
    budgetOf p.id p.boundNumerator p.boundDenominator = .ok b := by
  simp only [budgetParams, budgetOf, ratOf_pair]
  rfl

/-- The charge columns decode to the original charge. -/
theorem chargeOf_chargeParams (c : ErrorBudgetCharge) :
    let p := chargeParams c
    chargeOf p.accountId p.studyId p.alphaNumerator p.alphaDenominator = .ok c := by
  simp only [chargeParams, chargeOf, ratOf_pair]
  rfl

/-- Study parameters with the stored status and terminal pointer decode to the study. -/
theorem studyOfRow_studyParams (s : Study) (hv : s.specification.Valid)
    (ht : Json.specOfText? (Json.specToText s.specification) = .ok s.specification) :
    let p := studyParams s
    studyOfRow ⟨⟨p.id, p.specification, p.specificationDigest, p.scoreDigest, s.status.toDb,
      s.terminalEvaluation.map EvaluationId.value⟩,
      (SelectStudy.specializedPred_iff_validPred _).mp trivial⟩ = .ok s := by
  have he : (s.terminalEvaluation.map EvaluationId.value).map EvaluationId.mk =
      s.terminalEvaluation := by cases s.terminalEvaluation <;> rfl
  simp only [studyOfRow, studyParams, specificationOf, ht, (validate_ok_iff_valid _).mpr hv,
    digestOf_bytes, Status.ofDb_toDb, he]
  rfl

/-- The active row inserted at registration round-trips when its text decodes to the
valid specification. -/
theorem studyOfRow_registered (id : StudyId) (s : StudySpec) (hv : s.Valid)
    (ht : Json.specOfText? (Json.specToText s) = .ok s) :
    let p := studyParams (Study.registered id s)
    studyOfRow ⟨⟨p.id, p.specification, p.specificationDigest, p.scoreDigest, .active, none⟩,
      (SelectStudy.specializedPred_iff_validPred _).mp trivial⟩ = .ok (Study.registered id s) :=
  studyOfRow_studyParams (Study.registered id s) hv ht

/-- Study parameters with the stored status and terminal pointer decode to the study:
the text of a specification always reads back as that specification. -/
theorem studyOfRow_studyParams_total (s : Study) (hv : s.specification.Valid) :
    let p := studyParams s
    studyOfRow ⟨⟨p.id, p.specification, p.specificationDigest, p.scoreDigest, s.status.toDb,
      s.terminalEvaluation.map EvaluationId.value⟩,
      (SelectStudy.specializedPred_iff_validPred _).mp trivial⟩ = .ok s :=
  studyOfRow_studyParams s hv (Json.specOfText?_specToText s.specification)

/-- The active row inserted at registration round-trips for every valid specification. -/
theorem studyOfRow_registered_total (id : StudyId) (s : StudySpec) (hv : s.Valid) :
    let p := studyParams (Study.registered id s)
    studyOfRow ⟨⟨p.id, p.specification, p.specificationDigest, p.scoreDigest, .active, none⟩,
      (SelectStudy.specializedPred_iff_validPred _).mp trivial⟩ = .ok (Study.registered id s) :=
  studyOfRow_registered id s hv (Json.specOfText?_specToText s)

/-! ### Components -/

/-- The selected columns of a component insertion. -/
def componentData (p : InsertEvaluationComponent.Params) : SelectEvaluationComponents.RowData :=
  ⟨p.evaluationId, p.component, p.wealthNumerator, p.wealthDenominator⟩

private theorem component_ok {e : Evaluation} {i : Nat} {w : Rat}
    {p : InsertEvaluationComponent.Params} (h : componentParams e i w = .ok p) :
    ∃ r : SelectEvaluationComponents.Row, r.val = componentData p ∧
      r.val.evaluationId = e.id.value ∧
      natOf32 "evaluation_components" "component" r.val.component = .ok i ∧
      ratOf "evaluation_components" "wealth" r.val.wealthNumerator r.val.wealthDenominator =
        .ok w := by
  simp only [componentParams, bind_ok] at h
  obtain ⟨k, hk, _, _, hp⟩ := h
  cases hp
  unfold int32Of Codec.int32OfNat? at hk
  by_cases hi : i < 2 ^ 31
  · rw [ite_eq_left hi] at hk
    cases hk
    refine ⟨⟨_, (SelectEvaluationComponents.specializedPred_iff_validPred _).mp ?_⟩,
      rfl, rfl, ?_, ratOf_pair _ _ w⟩
    · refine ⟨bne_iff_ne.mpr ?_, rfl⟩
      change compare (0 : Int32) (Int32.ofNat i) ≠ .gt
      rw [Pgx.Constraint.SourceEvaluation.int32_compare, Int32.toInt_ofNat_of_lt hi]
      simp [Int.compare_ne_gt]
    · simp only [natOf32, Codec.natOfInt32?_ofNat hi]
  · rw [ite_eq_right hi] at hk
    cases hk

private theorem component_rows {e : Evaluation} {xs : List (Nat × Rat)}
    {ps : List InsertEvaluationComponent.Params}
    (h : xs.mapM (fun x => componentParams e x.1 x.2) = .ok ps) :
    ∃ rows : List SelectEvaluationComponents.Row, rows.map Subtype.val = ps.map componentData ∧
      rows.length = xs.length ∧ (rows.filter fun r => r.val.evaluationId == e.id.value) = rows ∧
      (rows.mapM fun r => natOf32 "evaluation_components" "component" r.val.component) =
        .ok (xs.map Prod.fst) ∧
      (rows.mapM fun r => ratOf "evaluation_components" "wealth" r.val.wealthNumerator
        r.val.wealthDenominator) = .ok (xs.map Prod.snd) := by
  induction xs generalizing ps with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨p, hp, h⟩ := bind_ok.mp h
    obtain ⟨qs, hqs, h⟩ := bind_ok.mp h
    cases h
    obtain ⟨r, hr, hid, hi, hw⟩ := component_ok hp
    obtain ⟨rows, hrows, hlen, hf, his, hws⟩ := ih hqs
    refine ⟨r :: rows, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_cons, hr, hrows]
    · rw [List.length_cons, List.length_cons, hlen]
    · simp [hid, hf]
    · rw [List.mapM_cons, hi, his]
      rfl
    · rw [List.mapM_cons, hw, hws]
      rfl

/-- Successful component insertions decode in index order to the component wealths. -/
theorem componentsOf_componentParams {e : Evaluation} {ps : List InsertEvaluationComponent.Params}
    (h : ((List.range e.components.length).zip e.components).mapM
      (fun x => componentParams e x.1 x.2) = .ok ps) :
    ∃ rows : List SelectEvaluationComponents.Row, rows.map Subtype.val = ps.map componentData ∧
      componentsOf e.id.value rows = .ok e.components := by
  obtain ⟨rows, hrows, hlen, hf, his, hws⟩ := component_rows h
  rw [List.map_fst_zip (by simp)] at his
  rw [List.map_snd_zip (by simp)] at hws
  simp only [List.length_zip, List.length_range, Nat.min_self] at hlen
  refine ⟨rows, hrows, ?_⟩
  unfold componentsOf
  rw [hf]
  refine bind_ok.mpr ⟨_, his, ?_⟩
  simp only [hlen, beq_self_eq_true]
  exact hws

/-! ### Verdicts -/

/-- Sorting verdicts preserves every verdict with its multiplicity. -/
theorem sortVerdicts_perm (vs : List Verdict) : (sortVerdicts vs).Perm vs :=
  List.mergeSort_perm _ _

/-- Sorted verdicts are in condition-name order. -/
theorem sortVerdicts_pairwise (vs : List Verdict) :
    (sortVerdicts vs).Pairwise (fun a b => a.name ≤ b.name) := by
  have h := List.pairwise_mergeSort (le := fun a b : Verdict => decide (a.name ≤ b.name))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => String.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => String.le_total _ _) vs
  simpa only [sortVerdicts, decide_eq_true_eq] using h

/-- Ordering the verdicts by condition name preserves the order written by `Postgres`. -/
theorem sortVerdicts_idempotent (vs : List Verdict) :
    sortVerdicts (sortVerdicts vs) = sortVerdicts vs := by
  apply List.mergeSort_of_pairwise
  simpa only [decide_eq_true_eq] using sortVerdicts_pairwise vs

/-- The selected row of a verdict insertion. -/
def verdictRow (p : InsertVerdict.Params) : SelectVerdicts.Row :=
  ⟨⟨p.evaluationId, p.condition, p.holds, p.inputsDigest⟩,
    (SelectVerdicts.specializedPred_iff_validPred _).mp trivial⟩

/-- Verdict rows preserve the inserted verdicts in row order. -/
theorem verdictsOf_verdictParams (e : Evaluation) (vs : List Verdict) :
    verdictsOf e.id.value (vs.map fun v => verdictRow (verdictParams e v)) = .ok vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    unfold verdictsOf at *
    rw [List.map_cons, List.filter_cons, ite_eq_left (by simp [verdictRow, verdictParams]),
      List.mapM_cons, ih]
    simp only [verdictRow, verdictParams, verdictOfRow, digestOf_bytes]
    rfl

/-- The deciding evaluation's rows in the condition-name order of `select_verdicts.sql`. -/
def terminalVerdictRows (st : Store) (s : Study) : List SelectVerdicts.Row :=
  match s.terminalEvaluation.bind st.evaluation with
  | none => []
  | some t => (sortVerdicts t.verdicts).map fun v => verdictRow (verdictParams t v)

/-- The failing names of the deciding evaluation in query order. -/
def terminalFailing (st : Store) (s : Study) : List String :=
  match s.terminalEvaluation.bind st.evaluation with
  | none => []
  | some t => failingOf (sortVerdicts t.verdicts)

/-- Decoding the selected terminal rows yields the failing names in condition-name order. -/
theorem terminalFailingOf_verdictParams (st : Store) (s : Study) :
    terminalFailingOf s.terminalEvaluation (terminalVerdictRows st s) =
      .ok (terminalFailing st s) := by
  unfold terminalVerdictRows terminalFailing
  cases s.terminalEvaluation with
  | none => rfl
  | some tid =>
    rw [Option.bind_some]
    cases ht : st.evaluation tid with
    | none => rfl
    | some t =>
      obtain ⟨_, _, rfl⟩ := evaluation_eq_some ht
      simp only [terminalFailingOf, verdictsOf_verdictParams]
      rfl

/-! ### Evaluations -/

private theorem vetoed_failing {st : Store} (hst : st.Invariant) {s : Study} (hs : s ∈ st.studies)
    (hterminal : ∀ t ∈ st.evaluations s.id, s.terminalEvaluation = some t.id →
      sortVerdicts t.verdicts = t.verdicts)
    {e : Evaluation} (he : e ∈ st.evaluations s.id) {names : List String}
    (hd : e.decision = .vetoed names) :
    ∃ tid, s.terminalEvaluation = some tid ∧ terminalFailing st s = names ∧
      (tid.value = e.id.value → failingOf e.verdicts = names) := by
  have hdec := hst.evaluationsDecided s hs
  cases hp : s.terminalEvaluation with
  | none =>
    rw [hst.active s hs hp e he] at hd
    cases hd
  | some tid =>
    rw [hp] at hdec
    obtain ⟨t, ht, htid, _, hall⟩ := hdec
    obtain ⟨u, hu, huid, _, hrepeats⟩ := hst.terminal s hs tid hp
    have htu : t = u := by
      apply Option.some.inj
      rw [← hst.evaluation_of_mem ht, ← hst.evaluation_of_mem hu, htid, huid]
    subst u
    have hle : t.prefixLength ≤ e.prefixLength := by
      apply Nat.le_of_not_lt
      intro hlt
      have hc := (hrepeats e he).1 hlt
      rw [hd] at hc
      cases hc
    have h := (hall t ht (Nat.le_refl _)).symm.trans (((hrepeats e he).2 hle).symm.trans hd)
    have hf : failingOf t.verdicts = names := ((decide_vetoed_iff _ _ _ _ _ _ _).mp h).2.2.symm
    refine ⟨tid, rfl, ?_, fun hid => ?_⟩
    · have hsorted := hterminal t ht (htid.symm ▸ hp)
      simp only [terminalFailing, hp, Option.bind_some, ← htid, hst.evaluation_of_mem ht,
        hsorted, hf]
    · have heq : t.id = e.id := htid.trans (congrArg EvaluationId.mk hid)
      have hte : t = e := by
        apply Option.some.inj
        rw [← hst.evaluation_of_mem ht, ← hst.evaluation_of_mem he, heq]
      exact hte ▸ hf

private theorem decision_of_stored {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies)
    (hterminal : ∀ t ∈ st.evaluations s.id, s.terminalEvaluation = some t.id →
      sortVerdicts t.verdicts = t.verdicts)
    {e : Evaluation} (he : e ∈ st.evaluations s.id) :
    Decision.ofLabel e.decision.toLabel
      (match s.terminalEvaluation with
       | some t => if t.value ≠ e.id.value ∧ e.decision.toLabel = .vetoed then
           terminalFailing st s else failingOf e.verdicts
       | none => failingOf e.verdicts) = e.decision := by
  cases hd : e.decision with
  | vetoed names =>
    obtain ⟨tid, hp, hf, heq⟩ := vetoed_failing hst hs hterminal he hd
    by_cases hid : tid.value = e.id.value
    · simp [hp, hid, heq hid, Decision.toLabel, Decision.ofLabel]
    · simp [hp, hid, hf, Decision.toLabel, Decision.ofLabel]
  | _ => rfl

/-- The selected columns of an evaluation insertion. -/
def evaluationData (p : InsertEvaluation.Params) : SelectEvaluations.RowData :=
  ⟨p.id, p.prefixLength, p.prefixDigest, p.evidenceNumerator, p.evidenceDenominator,
    p.decision, p.runtimeDigest⟩

/-- When the evaluation and the deciding evaluation have verdicts in condition-name
order, decoding the terminal verdict rows and then the evaluation recovers its
components, verdicts and decision, including a repeated veto. -/
theorem evaluationOfRows_evaluationParams {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies)
    (hterminal : ∀ t ∈ st.evaluations s.id, s.terminalEvaluation = some t.id →
      sortVerdicts t.verdicts = t.verdicts)
    {e : Evaluation} (he : e ∈ st.evaluations s.id)
    {vs : List Verdict} (hvs : e.verdicts = sortVerdicts vs)
    {p : InsertEvaluation.Params} (hp : evaluationParams s.id e = .ok p)
    {ps : List InsertEvaluationComponent.Params}
    (hc : ((List.range e.components.length).zip e.components).mapM
      (fun x => componentParams e x.1 x.2) = .ok ps) :
    ∃ r : SelectEvaluations.Row, ∃ rows : List SelectEvaluationComponents.Row,
      r.val = evaluationData p ∧ rows.map Subtype.val = ps.map componentData ∧
      (terminalFailingOf s.terminalEvaluation (terminalVerdictRows st s) >>= fun failing =>
        evaluationOfRows s.terminalEvaluation failing r rows
          ((sortVerdicts vs).map fun v => verdictRow (verdictParams e v))) = .ok e := by
  obtain ⟨rows, hrows, hcomps⟩ := componentsOf_componentParams hc
  simp only [evaluationParams, bind_ok] at hp
  obtain ⟨i, hi, _, _, hp⟩ := hp
  cases hp
  obtain ⟨hpos, hnat⟩ := int64_ok hi
  refine ⟨⟨_, (SelectEvaluations.specializedPred_iff_validPred _).mp ?_⟩, rows, rfl, hrows, ?_⟩
  · exact ⟨bne_iff_ne.mpr hpos, rfl⟩
  refine bind_ok.mpr ⟨_, terminalFailingOf_verdictParams st s, ?_⟩
  rw [← hvs]
  refine bind_ok.mpr ⟨_, hnat, ?_⟩
  refine bind_ok.mpr ⟨_, digestOf_bytes _ _ e.prefixDigest, ?_⟩
  refine bind_ok.mpr ⟨_, digestOf_bytes _ _ e.runtimeDigest, ?_⟩
  refine bind_ok.mpr ⟨_, ratOf_pair _ _ e.evidence, ?_⟩
  refine bind_ok.mpr ⟨_, hcomps, ?_⟩
  refine bind_ok.mpr ⟨_, verdictsOf_verdictParams e e.verdicts, ?_⟩
  exact congrArg (fun d => Except.ok (ε := Error) { e with decision := d })
    (decision_of_stored hst hs hterminal he)

/-- The inserted evaluation row carries the identities of the evaluation and
the study and decodes alone to the header of the evaluation. -/
theorem evaluationOfRows_header_evaluationParams {id : StudyId} {e : Evaluation}
    {p : InsertEvaluation.Params} (hp : evaluationParams id e = .ok p) :
    p.id = e.id.value ∧ p.studyId = id.value ∧
      ∃ r : SelectEvaluations.Row, r.val = evaluationData p ∧
        evaluationOfRows none [] r [] [] = .ok e.header := by
  simp only [evaluationParams, bind_ok] at hp
  obtain ⟨i, hi, _, _, hp⟩ := hp
  cases hp
  obtain ⟨hpos, hnat⟩ := int64_ok hi
  refine ⟨rfl, rfl, ⟨_, (SelectEvaluations.specializedPred_iff_validPred _).mp ?_⟩, rfl, ?_⟩
  · exact ⟨bne_iff_ne.mpr hpos, rfl⟩
  refine bind_ok.mpr ⟨_, hnat, ?_⟩
  refine bind_ok.mpr ⟨_, digestOf_bytes _ _ e.prefixDigest, ?_⟩
  refine bind_ok.mpr ⟨_, digestOf_bytes _ _ e.runtimeDigest, ?_⟩
  refine bind_ok.mpr ⟨_, ratOf_pair _ _ e.evidence, ?_⟩
  rfl

/-- The inserted component row names its evaluation and its wealth columns
decode to the wealth. -/
theorem ratOf_componentParams {e : Evaluation} {i : Nat} {w : Rat}
    {p : InsertEvaluationComponent.Params} (h : componentParams e i w = .ok p) :
    p.evaluationId = e.id.value ∧
      ratOf "evaluation_components" "wealth" p.wealthNumerator p.wealthDenominator = .ok w := by
  obtain ⟨r, hr, hid, -, hw⟩ := component_ok h
  rw [hr] at hid hw
  exact ⟨hid, hw⟩

/-- The component column of the inserted component row decodes to the index. -/
theorem natOf32_componentParams {e : Evaluation} {i : Nat} {w : Rat}
    {p : InsertEvaluationComponent.Params} (h : componentParams e i w = .ok p) :
    natOf32 "evaluation_components" "component" p.component = .ok i := by
  obtain ⟨r, hr, -, hi, -⟩ := component_ok h
  rw [hr] at hi
  exact hi

/-- The inserted verdict row decodes to the verdict. -/
theorem verdictOfRow_verdictParams (e : Evaluation) (v : Verdict) :
    verdictOfRow (verdictRow (verdictParams e v)) = .ok v := by
  simp only [verdictRow, verdictParams, verdictOfRow, digestOf_bytes]
  rfl

end Savi.Store
