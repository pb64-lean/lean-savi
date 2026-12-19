import Savi.Store.RoundTrip
import Savi.Store.Storage

/-!
# The runtime over checked queries as a storage backend

The contract of a backend of checked queries on a storage backend, query by
query: the atomicity of its transactions and what each select, insert and
update reads from and does to the store. A select returns its rows in the
order of its `ORDER BY`; an insert into a relation read back in an order
appends its row when the row's key lies beyond the keys stored. From a store
with the invariant the runtime writes its rows in that order, so under the
contract the runtime over the backend meets the contract of a storage
backend (`SqlContract.sound`), and so does the PostgreSQL runtime under the
contract on its generated queries (`Postgres.sound_of_contract`).
-/

namespace Savi

/-! ### What the rows of evaluations store -/

/-- The evaluation with the failing names of its decision erased: what its
rows store. -/
def Evaluation.erased (e : Evaluation) : Evaluation :=
  { e with decision := Decision.ofLabel e.decision.toLabel [] }

/-- The identity under which the backend stores the evaluation an identity
names: the identities of studies and evaluations share a spelling. -/
def Storage.evaluationKey {m : Type → Type} {ε : Type} (B : Storage m ε) (id : EvaluationId) :
    EvaluationId :=
  ⟨(B.key ⟨id.value⟩).value⟩

private theorem Storage.evaluationKey_eq {m : Type → Type} {ε : Type} {B : Storage m ε} {x : String}
    (h : B.key ⟨x⟩ = ⟨x⟩) : B.evaluationKey ⟨x⟩ = ⟨x⟩ :=
  congrArg (fun k : StudyId => (⟨k.value⟩ : EvaluationId)) h

namespace Store

open SaviDb.Queries

/-- The store with the failing names of every decision erased. -/
def erased (st : Store) : Store :=
  { st with evaluationRows := st.evaluationRows.map fun r => (r.1, r.2.erased) }

/-- The store with `f` applied to the evaluations of the identity. -/
def mapEvaluation (st : Store) (id : EvaluationId) (f : Evaluation → Evaluation) : Store :=
  { st with evaluationRows := st.evaluationRows.map fun r => if r.2.id = id then (r.1, f r.2) else r }

/-- The verdicts of the evaluation `t` of the study `id`; none when the study
has no such evaluation. -/
def terminalVerdicts (st : Store) (id : StudyId) (t : EvaluationId) : List Verdict :=
  match (st.evaluations id).find? fun e => Decidable.decide (e.id = t) with
  | some e => e.verdicts
  | none => []

/-- The failing names the row of the evaluation `e` of the study `id` decides
with: those of the study's terminal evaluation when it is another evaluation,
and its own otherwise. -/
def failing (st : Store) (id : StudyId) (e : Evaluation) : List String :=
  match (st.study id).bind Study.terminalEvaluation with
  | some t => if t = e.id then failingOf e.verdicts else failingOf (st.terminalVerdicts id t)
  | none => failingOf e.verdicts

/-- Every decision carries the failing names its row decides with
(`Store.failing`), as a load rebuilds it from its label. -/
def Rebuilt (st : Store) : Prop :=
  ∀ r ∈ st.evaluationRows,
    r.2.decision = Decision.ofLabel r.2.decision.toLabel (st.failing r.1 r.2)

/-- A study's terminal evaluation is among its evaluations, and no evaluation
of a study without one is `vetoed`. -/
def Settled (st : Store) : Prop :=
  ∀ s ∈ st.studies,
    match s.terminalEvaluation with
    | some t => ∃ e ∈ st.evaluations s.id, e.id = t
    | none => ∀ e ∈ st.evaluations s.id, e.decision.toLabel ≠ .vetoed

instance (st : Store) : Decidable st.Settled := by
  unfold Settled
  refine @List.decidableBAll _ _ (fun s => ?_) _
  cases s.terminalEvaluation <;> infer_instance

/-- A store with the invariant is settled. -/
theorem Invariant.settled {st : Store} (hst : st.Invariant) : st.Settled := by
  intro s hs
  cases ht : s.terminalEvaluation with
  | none =>
    intro e he
    rw [hst.active s hs ht e he]
    decide
  | some t =>
    obtain ⟨e, he, hid, -⟩ := hst.terminal s hs t ht
    exact ⟨e, he, hid⟩

/-! ### Erasure -/

private theorem rowsOf_map_snd {α : Type} (f : α → α) (rows : List (StudyId × α)) (id : StudyId) :
    rowsOf (rows.map fun r => (r.1, f r.2)) id = (rowsOf rows id).map f := by
  unfold rowsOf
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp [ih]

private theorem evaluations_erased (st : Store) (id : StudyId) :
    st.erased.evaluations id = (st.evaluations id).map Evaluation.erased :=
  rowsOf_map_snd _ _ _

private theorem terminalVerdicts_erased (st : Store) (id : StudyId) (t : EvaluationId) :
    st.erased.terminalVerdicts id t = st.terminalVerdicts id t := by
  unfold terminalVerdicts
  rw [evaluations_erased, List.find?_map,
    show ((fun e => Decidable.decide (e.id = t)) ∘ Evaluation.erased) =
      fun e : Evaluation => Decidable.decide (e.id = t) from rfl]
  cases (st.evaluations id).find? fun e => Decidable.decide (e.id = t) <;> rfl

private theorem failing_erased (st : Store) (id : StudyId) (e : Evaluation) :
    st.erased.failing id e.erased = st.failing id e := by
  simp only [failing, terminalVerdicts_erased]
  rfl

private theorem evaluation_erased (st : Store) (id : EvaluationId) :
    st.erased.evaluation id = (st.evaluation id).map Evaluation.erased := by
  unfold evaluation erased
  rw [List.find?_map,
    show ((fun r : StudyId × Evaluation => Decidable.decide (r.2.id = id)) ∘
      fun r : StudyId × Evaluation => (r.1, r.2.erased)) =
        fun r => Decidable.decide (r.2.id = id) from rfl]
  cases st.evaluationRows.find? fun r => Decidable.decide (r.2.id = id) <;> rfl

private theorem map_inj_on {α β : Type} (f : α → β) :
    ∀ l l' : List α, l.map f = l'.map f → (∀ a ∈ l, ∀ b ∈ l', f a = f b → a = b) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: l, b :: l', h, hinj => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hinj a (List.mem_cons_self ..) b (List.mem_cons_self ..) h.1,
      map_inj_on f l l' h.2 fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]

/-- Rebuilt stores with the same rows are equal. -/
theorem Rebuilt.eq_of_erased {st st' : Store} (hst : st.Rebuilt) (hst' : st'.Rebuilt)
    (h : st.erased = st'.erased) : st = st' := by
  have hrows : st.evaluationRows = st'.evaluationRows := by
    apply map_inj_on (fun r : StudyId × Evaluation => (r.1, r.2.erased))
    · exact congrArg Store.evaluationRows h
    · intro a ha b hb hab
      obtain ⟨hid, he⟩ := Prod.mk.inj hab
      have hf : st.failing a.1 a.2 = st'.failing b.1 b.2 := by
        rw [← failing_erased, ← failing_erased st', h, hid, he]
      have hl : a.2.decision.toLabel = b.2.decision.toLabel := by
        have := congrArg (fun e => e.decision.toLabel) he
        simpa only [Evaluation.erased, Decision.toLabel_ofLabel] using this
      have hd : a.2.decision = b.2.decision := by rw [hst a ha, hst' b hb, hf, hl]
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      cases a₂
      cases b₂
      simp only [Evaluation.erased, Evaluation.mk.injEq] at he
      simp only at hid hd
      simp only [Prod.mk.injEq, Evaluation.mk.injEq]
      exact ⟨hid, he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, hd,
        he.2.2.2.2.2.2.2⟩
  cases st
  cases st'
  simp only [erased, Store.mk.injEq] at h
  simp only at hrows
  simp only [Store.mk.injEq]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hrows, h.2.2.2.2.2.2⟩

private theorem mapEvaluation_id (st : Store) (id : EvaluationId) :
    st.mapEvaluation id (fun e => e) = st := by
  unfold mapEvaluation
  have : (st.evaluationRows.map fun r => if r.2.id = id then (r.1, r.2) else r) =
      st.evaluationRows := by
    conv => rhs; rw [← List.map_id st.evaluationRows]
    apply List.map_congr_left
    intro r _
    split <;> rfl
  rw [this]

private theorem mapEvaluation_comp (st : Store) (id : EvaluationId) (f g : Evaluation → Evaluation)
    (hf : ∀ e, (f e).id = e.id) :
    (st.mapEvaluation id f).mapEvaluation id g = st.mapEvaluation id (g ∘ f) := by
  unfold mapEvaluation
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  by_cases hr : r.2.id = id
  · simp [Function.comp, hr, hf]
  · simp [Function.comp, hr]

private theorem mapEvaluation_append_fresh {st : Store} {id : EvaluationId}
    {f : Evaluation → Evaluation} {sid : StudyId} {x : Evaluation}
    (hfresh : st.evaluation id = none) (hx : x.id = id) :
    Store.mapEvaluation { st with evaluationRows := st.evaluationRows ++ [(sid, x)] } id f =
      { st with evaluationRows := st.evaluationRows ++ [(sid, f x)] } := by
  have hrows : (st.evaluationRows.map fun r => if r.2.id = id then (r.1, f r.2) else r) =
      st.evaluationRows := by
    conv => rhs; rw [← List.map_id st.evaluationRows]
    apply List.map_congr_left
    intro r hr
    rw [ite_eq_right (Store.evaluation_eq_none.mp hfresh r.1 r.2 hr)]
    rfl
  simp only [mapEvaluation, List.map_append, hrows, List.map_cons, List.map_nil, hx, ite_true]

private theorem evaluation_mapEvaluation (st : Store) (id : EvaluationId)
    (f : Evaluation → Evaluation) (hf : ∀ e, (f e).id = e.id) :
    (st.mapEvaluation id f).evaluation id = (st.evaluation id).map f := by
  unfold Store.evaluation mapEvaluation
  rw [List.find?_map,
    show ((fun r : StudyId × Evaluation => Decidable.decide (r.2.id = id)) ∘
      fun r : StudyId × Evaluation => if r.2.id = id then (r.1, f r.2) else r) =
        fun r => Decidable.decide (r.2.id = id) from funext fun r => by
          by_cases hr : r.2.id = id <;> simp [Function.comp, hr, hf]]
  cases hfind : st.evaluationRows.find? fun r => Decidable.decide (r.2.id = id) with
  | none => rfl
  | some r =>
    have hr : r.2.id = id := by simpa using List.find?_some hfind
    simp [hr]

/-- The evaluation an identity finds once `f` is applied to its evaluations
in the erased store is `f` of the one it found. -/
private theorem evaluation_of_mapEvaluation {st st' : Store} {id : EvaluationId}
    {f : Evaluation → Evaluation} (h : st'.erased = st.erased.mapEvaluation id f)
    (hf : ∀ e, (f e).id = e.id) {e' : Evaluation} (he' : st'.evaluation id = some e') :
    ∃ e, st.evaluation id = some e ∧ e'.erased = f e.erased := by
  have key := evaluation_erased st' id
  rw [h, evaluation_mapEvaluation _ _ _ hf, evaluation_erased, he'] at key
  cases hst : st.evaluation id with
  | none => rw [hst] at key; cases key
  | some e =>
    rw [hst] at key
    exact ⟨e, rfl, (Option.some.inj key).symm⟩

/-- The evaluation an identity new to a store finds once a row with it is
appended to the erased store is that row. -/
private theorem evaluation_of_append {st st' : Store} {sid : StudyId} {x : Evaluation}
    (hfresh : st.evaluation x.id = none)
    (h : st'.erased = { st.erased with evaluationRows := st.erased.evaluationRows ++ [(sid, x)] })
    {e' : Evaluation} (he' : st'.evaluation x.id = some e') : e'.erased = x := by
  have key := evaluation_erased st' x.id
  have hold : st.erased.evaluation x.id = none := by
    rw [evaluation_erased, hfresh]
    rfl
  rw [h, he'] at key
  unfold Store.evaluation at key hold
  rw [List.find?_append, Option.map_eq_none_iff.mp hold] at key
  simpa using key.symm

/-- A prefix length beyond those of a study's evaluations, when the identity
is new to the store, is so in the erased store. -/
private theorem prefix_erased {st : Store} {id : StudyId} {e : Evaluation}
    (h : st.evaluation e.id = none → ∀ e' ∈ st.evaluations id, e'.prefixLength < e.prefixLength) :
    st.erased.evaluation e.id = none →
      ∀ e' ∈ st.erased.evaluations id, e'.prefixLength < e.prefixLength := by
  intro hnone e' he'
  rw [evaluation_erased, Option.map_eq_none_iff] at hnone
  rw [evaluations_erased] at he'
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
  exact h hnone e₀ he₀

private theorem erased_foldl_markTerminal (l : List (StudyId × EvaluationId)) (st : Store) :
    (l.foldl (fun st m => st.markTerminal m.1 m.2) st).erased =
      l.foldl (fun st m => st.markTerminal m.1 m.2) st.erased := by
  induction l generalizing st with
  | nil => rfl
  | cons m l ih => exact ih _

/-! ### The contract -/

variable {m : Type → Type} [Monad m] [MonadExcept Error m] [TicketSource m]

/-- The contract of a backend of checked queries on a storage backend, the
modeling assumption on a database behind the runtime over the queries. Runs
compose as those of an exception monad. A read-only transaction runs its
body on the store it began on and leaves the store as it is. A writing
transaction rolls back or commits one run of its body. Each select leaves
the store as it is and returns the rows of the store under the stored
identity (`Storage.key`): in the row order of the store for enrollments,
admissions and evaluations with their components and verdicts, which is the
order of the select's `ORDER BY` (`ordinal`; `position`; `prefix_length`,
`evaluated_at`, `id`; `component`; `condition COLLATE "C"`), and in any
order for scores, exclusions and charges. Each insert appends the row it
decodes to; an insert into a relation read back in an order does so when the
key of the row lies beyond the keys stored, where the `ORDER BY` places it
last: an ordinal, a position or a prefix length greater than those of the
study's rows, the component index that is the count of the evaluation's
components, a condition name not before those of the evaluation's verdicts.
`insert_study.sql` and `insert_evaluation.sql` insert under an identity new
to the store when they report one row; `mark_terminal.sql` sets the terminal
evaluation when it reports one row. Rows store no failing names: inserts and
the update act on the store with them erased (`Store.erased`), and the store
is the one a load rebuilds (`Store.Rebuilt`). -/
structure SqlContract (B : Storage m Error) (sql : SqlBackend m) : Prop where
  /-- `pure` returns its value and leaves the store as it is. -/
  runPure : ∀ {α : Type} (a : α) d r d', B.Runs (pure a : m α) d r d' →
    r = .ok a ∧ B.view d' = B.view d
  /-- A sequence runs its first program and, when that returns, the second
  from the state it leaves; when the first fails, the sequence fails with its
  error in the state it leaves. -/
  runBind : ∀ {α β : Type} (x : m α) (f : α → m β) d r d', B.Runs (x >>= f) d r d' →
    (∃ a d₁, B.Runs x d (.ok a) d₁ ∧ B.Runs (f a) d₁ r d') ∨
      ∃ e, B.Runs x d (.error e) d' ∧ r = .error e
  /-- `throw` does not return. -/
  runThrow : ∀ {α : Type} (e : Error) d r d', B.Runs (throw e : m α) d r d' → ∀ a, r ≠ .ok a
  /-- A draw leaves the store as it is. -/
  runDraw : ∀ d r d', B.Runs (TicketSource.draw : m Ticket) d r d' → B.view d' = B.view d
  /-- A read-only transaction leaves the store as it is and returns what a
  run of its body on that store returns. -/
  snapshot : ∀ {α : Type} (body : sql.Session → m α) d r d',
    B.Runs (sql.transact true body) d r d' →
      B.view d' = B.view d ∧ ∀ a, r = .ok a → ∃ s d₁, B.Runs (body s) d (.ok a) d₁
  /-- A writing transaction rolls back and does not return, or commits one
  run of its body, returning only what that run returns. Under
  `READ COMMITTED` a body is one run on the store it commits to when it takes
  the row lock of its study or of its budget account before it reads, as the
  writing operations of the runtime do; a registration that names no account
  reads only the row of the identity it drew, and `insert_study.sql` reports
  a concurrent claim of that identity. -/
  commit : ∀ {α : Type} (body : sql.Session → m α) d r d',
    B.Runs (sql.transact false body) d r d' →
      (B.view d' = B.view d ∧ ∀ a, r ≠ .ok a) ∨
        ∃ s a, B.Runs (body s) d (.ok a) d' ∧ ∀ b, r = .ok b → b = a
  /-- `select_study.sql` returns the study row of the identity. -/
  selectStudy : ∀ s p d row d', B.Runs ((sql.ops s).selectStudy p) d (.ok row) d' →
    B.view d' = B.view d ∧
      match row with
      | none => (B.view d).study (B.key ⟨p.id⟩) = none
      | some row => ∀ x, studyOfRow row = .ok x → (B.view d).study (B.key ⟨p.id⟩) = some x
  /-- `lock_study.sql` returns a row exactly when the study is stored. -/
  lockStudy : ∀ s p d row d', B.Runs ((sql.ops s).lockStudy p) d (.ok row) d' →
    B.view d' = B.view d ∧ row.isSome = ((B.view d).study (B.key ⟨p.id⟩)).isSome
  /-- `select_enrollments.sql` returns the study's enrollments in the order of
  their ordinals, the row order of the store. -/
  selectEnrollments : ∀ s p d rows d', B.Runs ((sql.ops s).selectEnrollments p) d (.ok rows) d' →
    B.view d' = B.view d ∧ ∀ xs, rows.toList.mapM enrollmentOfRow = .ok xs →
      xs = (B.view d).enrollments (B.key ⟨p.studyId⟩)
  /-- `select_scores.sql` returns the study's scores in some order. -/
  selectScores : ∀ s p d rows d', B.Runs ((sql.ops s).selectScores p) d (.ok rows) d' →
    B.view d' = B.view d ∧ ∀ xs, rows.toList.mapM scoreOfRow = .ok xs →
      xs.Perm ((B.view d).studyScores (B.key ⟨p.studyId⟩))
  /-- `select_admissions.sql` returns the study's admissions in the order of
  their positions, the row order of the store. -/
  selectAdmissions : ∀ s p d rows d', B.Runs ((sql.ops s).selectAdmissions p) d (.ok rows) d' →
    B.view d' = B.view d ∧ ∀ xs, rows.toList.mapM admissionOfRow = .ok xs →
      xs = (B.view d).admissions (B.key ⟨p.studyId⟩)
  /-- `select_exclusions.sql` returns the study's exclusions in some order. -/
  selectExclusions : ∀ s p d rows d', B.Runs ((sql.ops s).selectExclusions p) d (.ok rows) d' →
    B.view d' = B.view d ∧
      (rows.toList.map exclusionOfRow).Perm ((B.view d).exclusions (B.key ⟨p.studyId⟩))
  /-- `select_evaluations.sql` returns the rows of the study's evaluations in
  the order of their prefix lengths, the row order of the store. -/
  selectEvaluations : ∀ s p d rows d', B.Runs ((sql.ops s).selectEvaluations p) d (.ok rows) d' →
    B.view d' = B.view d ∧
      ∀ xs, rows.toList.mapM (fun r => evaluationOfRows none [] r [] []) = .ok xs →
        xs = ((B.view d).evaluations (B.key ⟨p.studyId⟩)).map Evaluation.header
  /-- `select_evaluation_components.sql` returns the components of each of the
  study's evaluations in the order of their indices, the order of the
  evaluation's components. -/
  selectEvaluationComponents : ∀ s p d rows d',
    B.Runs ((sql.ops s).selectEvaluationComponents p) d (.ok rows) d' →
      B.view d' = B.view d ∧ ∀ e ∈ (B.view d).evaluations (B.key ⟨p.studyId⟩),
        ∀ xs, componentsOf e.id.value rows.toList = .ok xs → xs = e.components
  /-- `select_verdicts.sql` returns the verdicts of each of the study's
  evaluations in the order of their condition names, the order of the
  evaluation's verdicts, and no other row. -/
  selectVerdicts : ∀ s p d rows d', B.Runs ((sql.ops s).selectVerdicts p) d (.ok rows) d' →
    B.view d' = B.view d ∧
      (∀ r ∈ rows.toList, ∃ e ∈ (B.view d).evaluations (B.key ⟨p.studyId⟩),
        e.id.value = r.val.evaluationId) ∧
      ∀ e ∈ (B.view d).evaluations (B.key ⟨p.studyId⟩),
        ∀ xs, verdictsOf e.id.value rows.toList = .ok xs → xs = e.verdicts
  /-- `select_budget.sql` returns the row of the account. -/
  selectBudget : ∀ s p d row d', B.Runs ((sql.ops s).selectBudget p) d (.ok row) d' →
    B.view d' = B.view d ∧
      match row with
      | none => (B.view d).budget ⟨p.id⟩ = none
      | some row => ∀ x, budgetOf row.val.id row.val.boundNumerator row.val.boundDenominator = .ok x →
          (B.view d).budget ⟨p.id⟩ = some x
  /-- `lock_budget.sql` returns a row exactly when the account is stored. -/
  lockBudget : ∀ s p d row d', B.Runs ((sql.ops s).lockBudget p) d (.ok row) d' →
    B.view d' = B.view d ∧ row.isSome = ((B.view d).budget ⟨p.id⟩).isSome
  /-- `select_account_charges.sql` returns the account's charges in some
  order. -/
  selectAccountCharges : ∀ s p d rows d',
    B.Runs ((sql.ops s).selectAccountCharges p) d (.ok rows) d' →
      B.view d' = B.view d ∧
        ∀ xs, rows.toList.mapM (fun c => chargeOf c.val.accountId c.val.studyId c.val.alphaNumerator
            c.val.alphaDenominator) = .ok xs →
          xs.Perm ((B.view d).errorBudgetCharges.filter fun c =>
            Decidable.decide (c.account = ⟨p.accountId⟩))
  /-- `select_evaluation_id.sql` returns no row only when no evaluation of
  any study has the identity. -/
  selectEvaluationId : ∀ s p d row d', B.Runs ((sql.ops s).selectEvaluationId p) d (.ok row) d' →
    B.view d' = B.view d ∧ (row = none → (B.view d).evaluation (B.evaluationKey ⟨p.id⟩) = none)
  /-- `insert_study.sql` reporting one row appends an active study under an
  identity new to the store. -/
  insertStudy : ∀ s p d c d', B.Runs ((sql.ops s).insertStudy p) d (.ok c) d' →
    c.tag = "INSERT 0 1" →
      (B.view d).study (B.key ⟨p.id⟩) = none ∧
        ∀ (row : SelectStudy.Row) x,
          row.val = ⟨p.id, p.specification, p.specificationDigest, p.scoreDigest, .active, none⟩ →
          studyOfRow row = .ok x →
            (B.view d').erased = { (B.view d).erased with
              studies := (B.view d).studies ++ [{ x with id := B.key ⟨p.id⟩ }] }
  /-- `insert_charge.sql` appends the charge. -/
  insertCharge : ∀ s p d c d', B.Runs ((sql.ops s).insertCharge p) d (.ok c) d' →
    ∀ x, chargeOf p.accountId p.studyId p.alphaNumerator p.alphaDenominator = .ok x →
      (B.view d').erased = { (B.view d).erased with
        errorBudgetCharges := (B.view d).errorBudgetCharges ++ [{ x with study := B.key ⟨p.studyId⟩ }] }
  /-- `insert_enrollment.sql` appends the enrollment when its ordinal is
  greater than those of the study's enrollments: `ORDER BY ordinal` reads it
  back last. -/
  insertEnrollment : ∀ s p d c d', B.Runs ((sql.ops s).insertEnrollment p) d (.ok c) d' →
    ∀ (row : SelectEnrollments.Row) x,
      row.val = ⟨p.ordinal, p.unitId, p.ticket, p.selected, p.arm, p.propensityNumerator,
        p.propensityDenominator⟩ →
      enrollmentOfRow row = .ok x →
      (∀ e ∈ (B.view d).enrollments (B.key ⟨p.studyId⟩), e.ordinal < x.ordinal) →
        (B.view d').erased = { (B.view d).erased with
          enrollmentRows := (B.view d).enrollmentRows ++ [(B.key ⟨p.studyId⟩, x)] }
  /-- `insert_score.sql` appends the score. -/
  insertScore : ∀ s p d c d', B.Runs ((sql.ops s).insertScore p) d (.ok c) d' →
    ∀ (row : SelectScores.Row) x,
      row.val = ⟨p.unitId, p.arm, p.valueNumerator, p.valueDenominator, p.clipped⟩ →
      scoreOfRow row = .ok x →
        (B.view d').erased = { (B.view d).erased with
          scoreRows := (B.view d).scoreRows ++ [(B.key ⟨p.studyId⟩, x)] }
  /-- `insert_admission.sql` appends the admission when its position is
  greater than those of the study's admissions: `ORDER BY position` reads it
  back last. -/
  insertAdmission : ∀ s p d c d', B.Runs ((sql.ops s).insertAdmission p) d (.ok c) d' →
    ∀ (row : SelectAdmissions.Row) x, row.val = ⟨p.position, p.unitId⟩ →
      admissionOfRow row = .ok x →
      (∀ a ∈ (B.view d).admissions (B.key ⟨p.studyId⟩), a.position < x.position) →
        (B.view d').erased = { (B.view d).erased with
          admissionRows := (B.view d).admissionRows ++ [(B.key ⟨p.studyId⟩, x)] }
  /-- `insert_exclusion.sql` appends the exclusion. -/
  insertExclusion : ∀ s p d c d', B.Runs ((sql.ops s).insertExclusion p) d (.ok c) d' →
    (B.view d').erased = { (B.view d).erased with
      exclusionRows := (B.view d).exclusionRows ++ [(B.key ⟨p.studyId⟩, ⟨⟨p.unitId⟩, p.rule⟩)] }
  /-- `insert_evaluation.sql` reporting one row inserts under an identity new
  to the store, and appends the evaluation row when its prefix length is
  greater than those of the study's evaluations: `ORDER BY prefix_length,
  evaluated_at, id` reads it back last, whatever its time and identity. The
  time is `now()`, the start of the transaction, which does not order the
  evaluations of one prefix length as they are inserted. -/
  insertEvaluation : ∀ s p d c d', B.Runs ((sql.ops s).insertEvaluation p) d (.ok c) d' →
    c.tag = "INSERT 0 1" →
      (B.view d).evaluation (B.evaluationKey ⟨p.id⟩) = none ∧
        ∀ (row : SelectEvaluations.Row) x, row.val = evaluationData p →
          evaluationOfRows none [] row [] [] = .ok x →
          (∀ e ∈ (B.view d).evaluations (B.key ⟨p.studyId⟩), e.prefixLength < x.prefixLength) →
            (B.view d').erased = { (B.view d).erased with
              evaluationRows := (B.view d).erased.evaluationRows ++
                [(B.key ⟨p.studyId⟩, { x with id := B.evaluationKey ⟨p.id⟩ })] }
  /-- `insert_evaluation_component.sql` appends the wealth to the components
  of the evaluation when its index is their count: after the components
  `0, 1, ...` before it, `ORDER BY component` reads it back last. -/
  insertEvaluationComponent : ∀ s p d c d',
    B.Runs ((sql.ops s).insertEvaluationComponent p) d (.ok c) d' →
      ∀ w, ratOf "evaluation_components" "wealth" p.wealthNumerator p.wealthDenominator = .ok w →
        (∀ e, (B.view d).evaluation (B.evaluationKey ⟨p.evaluationId⟩) = some e →
          natOf32 "evaluation_components" "component" p.component = .ok e.components.length) →
        (B.view d').erased = (B.view d).erased.mapEvaluation (B.evaluationKey ⟨p.evaluationId⟩)
          fun e => { e with components := e.components ++ [w] }
  /-- `insert_verdict.sql` appends the verdict to those of the evaluation when
  no verdict of the evaluation has a condition name after its own in
  code-point order: `ORDER BY condition COLLATE "C"` reads it back last. -/
  insertVerdict : ∀ s p d c d', B.Runs ((sql.ops s).insertVerdict p) d (.ok c) d' →
    ∀ v, verdictOfRow (verdictRow p) = .ok v →
      (∀ e, (B.view d).evaluation (B.evaluationKey ⟨p.evaluationId⟩) = some e →
        ∀ u ∈ e.verdicts, u.name ≤ v.name) →
      (B.view d').erased = (B.view d).erased.mapEvaluation (B.evaluationKey ⟨p.evaluationId⟩)
        fun e => { e with verdicts := e.verdicts ++ [v] }
  /-- `mark_terminal.sql` reporting one row makes the study terminal with the
  evaluation. -/
  markTerminal : ∀ s p d c d', B.Runs ((sql.ops s).markTerminal p) d (.ok c) d' →
    c.tag = "UPDATE 1" →
      (B.view d').erased =
        (B.view d).erased.markTerminal (B.key ⟨p.id⟩) (B.evaluationKey ⟨p.terminalEvaluation⟩)
  /-- Every stored study's identity is a fixed point of `B.key`. -/
  keyFixed : ∀ d s, s ∈ (B.view d).studies → B.key s.id = s.id
  /-- Every drawn identity is a fixed point of `B.key`. -/
  keyDrawn : ∀ a b c, B.key ⟨uuidOfTickets a b c⟩ = ⟨uuidOfTickets a b c⟩
  /-- The store is the one a load rebuilds. -/
  rebuilt : ∀ d, (B.view d).Rebuilt

/-! ### Decoding -/

private theorem except_bind {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem mapError_ok {α : Type} {x : Except Savi.Error α} {a : α}
    (h : x.mapError Error.refused = .ok a) : x = .ok a := by
  cases x with
  | ok b => exact congrArg Except.ok (Except.ok.inj h)
  | error e => cases h

private theorem ofLabel_congr {label : SaviDb.Types.SaviDecision} (a b : List String)
    (h : label = .vetoed → a = b) : Decision.ofLabel label a = Decision.ofLabel label b := by
  cases label <;> first | rfl | exact congrArg _ (h rfl)

private theorem mapM_cons_ok {α β : Type} {f : α → Except Error β} {a : α} {l : List α}
    {ys : List β} (h : (a :: l).mapM f = .ok ys) :
    ∃ b bs, f a = .ok b ∧ l.mapM f = .ok bs ∧ ys = b :: bs := by
  rw [List.mapM_cons] at h
  obtain ⟨b, hb, h⟩ := except_bind.mp h
  obtain ⟨bs, hbs, h⟩ := except_bind.mp h
  cases h
  exact ⟨b, bs, hb, hbs, rfl⟩

private theorem enrollmentParams_studyId {id : StudyId} {e : Enrollment}
    {p : InsertEnrollment.Params} (hp : enrollmentParams id e = .ok p) : p.studyId = id.value := by
  simp only [enrollmentParams, except_bind] at hp
  obtain ⟨i, -, hp⟩ := hp
  split at hp
  · obtain ⟨_, _, hp⟩ := except_bind.mp hp
    cases hp
    rfl
  · cases hp
    rfl

private theorem admissionParams_studyId {id : StudyId} {a : Admission}
    {p : InsertAdmission.Params} (hp : admissionParams id a = .ok p) : p.studyId = id.value := by
  obtain ⟨i, -, hp⟩ := except_bind.mp hp
  cases hp
  rfl

/-- The failing names a load decodes for a terminal study are those of the
verdicts of its terminal evaluation. -/
private theorem terminalFailing_loaded {st : Store} {id : StudyId} {t : EvaluationId}
    {vrows : List SelectVerdicts.Row}
    (hjoin : ∀ r ∈ vrows, ∃ e ∈ st.evaluations id, e.id.value = r.val.evaluationId)
    (hverdicts : ∀ e ∈ st.evaluations id, ∀ xs, verdictsOf e.id.value vrows = .ok xs →
      xs = e.verdicts)
    {tf : List String} (htf : terminalFailingOf (some t) vrows = .ok tf) :
    tf = failingOf (st.terminalVerdicts id t) := by
  unfold terminalFailingOf at htf
  dsimp only at htf
  cases hvs : verdictsOf t.value vrows with
  | error e => rw [hvs] at htf; cases htf
  | ok tvs =>
    rw [hvs] at htf
    cases htf
    unfold terminalVerdicts
    cases hfind : (st.evaluations id).find? fun e => Decidable.decide (e.id = t) with
    | some et =>
      have het : et.id = t := by simpa using List.find?_some hfind
      rw [← het] at hvs
      rw [hverdicts et (List.mem_of_find?_eq_some hfind) tvs hvs]
    | none =>
      have hnone : (vrows.filter fun v => v.val.evaluationId == t.value) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr hrt
        obtain ⟨e, he, hid⟩ := hjoin r hr
        have := List.find?_eq_none.mp hfind e he
        apply this
        simp only [decide_eq_true_eq]
        cases e with
        | mk eid _ _ _ _ _ _ _ =>
          cases eid
          cases t
          simp only [beq_iff_eq] at hrt
          simp_all
      unfold verdictsOf at hvs
      rw [hnone] at hvs
      cases hvs
      rfl

/-- One decoded evaluation is the stored one with its header. -/
private theorem evaluation_loaded {st : Store} (hreb : st.Rebuilt) {id : StudyId} {study : Study}
    (hstudy : st.study id = some study)
    {crows : List SelectEvaluationComponents.Row} {vrows : List SelectVerdicts.Row}
    (hcomps : ∀ e ∈ st.evaluations id, ∀ xs, componentsOf e.id.value crows = .ok xs →
      xs = e.components)
    (hjoin : ∀ r ∈ vrows, ∃ e ∈ st.evaluations id, e.id.value = r.val.evaluationId)
    (hverdicts : ∀ e ∈ st.evaluations id, ∀ xs, verdictsOf e.id.value vrows = .ok xs →
      xs = e.verdicts)
    {tf : List String} (htf : terminalFailingOf study.terminalEvaluation vrows = .ok tf)
    {r : SelectEvaluations.Row} {e e' : Evaluation}
    (he : evaluationOfRows study.terminalEvaluation tf r crows vrows = .ok e)
    (he' : e' ∈ st.evaluations id) (hh : e.header = e'.header) : e = e' := by
  rw [evaluationOfRows_eq] at he
  obtain ⟨x, hx, he⟩ := except_bind.mp he
  obtain ⟨comps, hc, he⟩ := except_bind.mp he
  obtain ⟨vs, hv, he⟩ := except_bind.mp he
  cases he
  obtain ⟨hid, hlabel, -⟩ := evaluationOfRows_header hx
  cases e' with
  | mk id' n' pd' comps' ev' vs' dec' rd' =>
  cases x with
  | mk xid xn xpd xcomps xev xvs xdec xrd =>
  simp only [Evaluation.header, Evaluation.mk.injEq, Decision.toLabel_ofLabel, true_and] at hh
  obtain ⟨rfl, rfl, rfl, rfl, hdec, rfl⟩ := hh
  simp only at hid hlabel
  have hlab : r.val.decision = dec'.toLabel := by
    have := congrArg Decision.toLabel hdec
    simpa only [Decision.toLabel_ofLabel] using this
  have hrid : r.val.id = xid.value := by rw [hid]
  have hcs : comps = comps' := hcomps _ he' comps (by rw [← hrid]; exact hc)
  have hvs : vs = vs' := hverdicts _ he' vs (by rw [← hrid]; exact hv)
  subst hcs hvs
  have hrow := hreb (id, _) ((mem_rowsOf _ _ _).mp he')
  simp only [failing, hstudy, Option.bind_some] at hrow
  simp only [Evaluation.mk.injEq, true_and, and_true]
  rw [hlab]
  refine (ofLabel_congr _ _ ?_).trans hrow.symm
  intro hvetoed
  cases ht : study.terminalEvaluation with
  | none => rfl
  | some t =>
    rw [ht] at htf
    have htf := terminalFailing_loaded hjoin hverdicts htf
    dsimp only
    by_cases hte : t = xid
    · subst hte
      rw [ite_eq_right fun hc => hc.1 hrid.symm, ite_eq_left rfl]
    · have : t.value ≠ r.val.id := by
        rw [hrid]
        intro hval
        apply hte
        cases t
        cases xid
        exact congrArg EvaluationId.mk hval
      rw [ite_eq_left ⟨this, hvetoed⟩, ite_eq_right hte, htf]

/-- The decoded evaluations of a study are the stored ones. -/
private theorem evaluations_loaded {st : Store} (hreb : st.Rebuilt) {id : StudyId} {study : Study}
    (hstudy : st.study id = some study)
    {crows : List SelectEvaluationComponents.Row} {vrows : List SelectVerdicts.Row}
    (hcomps : ∀ e ∈ st.evaluations id, ∀ xs, componentsOf e.id.value crows = .ok xs →
      xs = e.components)
    (hjoin : ∀ r ∈ vrows, ∃ e ∈ st.evaluations id, e.id.value = r.val.evaluationId)
    (hverdicts : ∀ e ∈ st.evaluations id, ∀ xs, verdictsOf e.id.value vrows = .ok xs →
      xs = e.verdicts)
    {tf : List String} (htf : terminalFailingOf study.terminalEvaluation vrows = .ok tf) :
    ∀ (rows : List SelectEvaluations.Row) (evs stored : List Evaluation),
      (∀ e ∈ stored, e ∈ st.evaluations id) →
      rows.mapM (fun r => evaluationOfRows study.terminalEvaluation tf r crows vrows) = .ok evs →
      (∀ xs, rows.mapM (fun r => evaluationOfRows none [] r [] []) = .ok xs →
        xs = stored.map Evaluation.header) →
      evs = stored := by
  intro rows
  induction rows with
  | nil =>
    intro evs stored _ hevs hrows
    cases hevs
    have := hrows [] rfl
    cases stored with
    | nil => rfl
    | cons _ _ => cases this
  | cons r rows ih =>
    intro evs stored hstored hevs hrows
    obtain ⟨e, es, he, hes, rfl⟩ := mapM_cons_ok hevs
    have hdec := he
    rw [evaluationOfRows_eq] at hdec
    obtain ⟨x, hx, hrest⟩ := except_bind.mp hdec
    clear hdec
    obtain ⟨comps, -, hrest⟩ := except_bind.mp hrest
    obtain ⟨vs, -, hrest⟩ := except_bind.mp hrest
    cases hrest
    obtain ⟨-, hlabel, hxh⟩ := evaluationOfRows_header hx
    have hheader : ∀ xs, rows.mapM (fun r => evaluationOfRows none [] r [] []) = .ok xs →
        ∃ e' rest, stored = e' :: rest ∧ x = e'.header ∧ xs = rest.map Evaluation.header := by
      intro xs hxs
      have := hrows (x :: xs) (by rw [List.mapM_cons, hx, hxs]; rfl)
      cases stored with
      | nil => cases this
      | cons e' rest =>
        simp only [List.map_cons, List.cons.injEq] at this
        exact ⟨e', rest, rfl, this.1, this.2⟩
    cases hxs : rows.mapM (fun r => evaluationOfRows none [] r [] []) with
    | error err =>
      exfalso
      have : ∀ (l : List SelectEvaluations.Row) (ys : List Evaluation),
          l.mapM (fun r => evaluationOfRows study.terminalEvaluation tf r crows vrows) = .ok ys →
          ∃ xs, l.mapM (fun r => evaluationOfRows none [] r [] []) = .ok xs := by
        intro l
        induction l with
        | nil => exact fun _ _ => ⟨[], rfl⟩
        | cons a l ihl =>
          intro ys hys
          obtain ⟨b, bs, hb, hbs, -⟩ := mapM_cons_ok hys
          rw [evaluationOfRows_eq] at hb
          obtain ⟨y, hy, -⟩ := except_bind.mp hb
          obtain ⟨xs, hxs⟩ := ihl bs hbs
          exact ⟨y :: xs, by rw [List.mapM_cons, hy, hxs]; rfl⟩
      obtain ⟨xs, hxs'⟩ := this rows es hes
      rw [hxs] at hxs'
      cases hxs'
    | ok xs =>
      obtain ⟨e', rest, rfl, hxe, hxs'⟩ := hheader xs hxs
      have hmem := hstored e' (List.mem_cons_self ..)
      have hee : _ = e' := evaluation_loaded hreb hstudy hcomps hjoin hverdicts htf he hmem (by
        rw [← hxe, ← hxh]
        simp only [Evaluation.header, Decision.toLabel_ofLabel, hlabel])
      rw [hee, ih es rest (fun e he => hstored e (List.mem_cons_of_mem _ he)) hes
        (fun ys hys => by rw [hxs] at hys; cases hys; exact hxs')]

/-- The appended rows are of the study `id`: every appended study is active
without a terminal evaluation under a valid specification, and every appended
evaluation and terminal mark has the identity `evalId`. -/
def Appended.Under (a : Appended) (id : StudyId) (evalId : EvaluationId) : Prop :=
  (∀ x ∈ a.studies, x.id = id ∧ x.status = .active ∧ x.terminalEvaluation = none ∧
    x.specification.Valid) ∧
  (∀ x ∈ a.charges, x.study = id) ∧
  (∀ x ∈ a.enrollments, x.1 = id) ∧
  (∀ x ∈ a.scores, x.1 = id) ∧
  (∀ x ∈ a.admissions, x.1 = id) ∧
  (∀ x ∈ a.exclusions, x.1 = id) ∧
  (∀ x ∈ a.evaluations, x.1 = id ∧ x.2.id = evalId) ∧
  (∀ x ∈ a.terminal, x.1 = id ∧ x.2 = evalId)

/-- The appended rows arrive in the order of their keys, the order the
selects read them back in: at most one enrollment, its ordinal beyond those
of its study's enrollments in `st`; at most one admission, its position
beyond those of its study's admissions; and at most one evaluation, its
verdicts in the order of their names and, when its identity is new to `st`,
its prefix length beyond those of its study's evaluations. -/
def Appended.Ordered (a : Appended) (st : Store) : Prop :=
  (∀ x ∈ a.enrollments, a.enrollments = [x] ∧
    ∀ e ∈ st.enrollments x.1, e.ordinal < x.2.ordinal) ∧
  (∀ x ∈ a.admissions, a.admissions = [x] ∧
    ∀ e ∈ st.admissions x.1, e.position < x.2.position) ∧
  (∀ x ∈ a.evaluations, a.evaluations = [x] ∧
    x.2.verdicts.Pairwise (fun u v => u.name ≤ v.name) ∧
    (st.evaluation x.2.id = none →
      ∀ e ∈ st.evaluations x.1, e.prefixLength < x.2.prefixLength))

/-- The appended rows are rows of the study `id` other than evaluations and
terminal marks. -/
private def Appended.Plain (a : Appended) (id : StudyId) : Prop :=
  (∀ evalId, a.Under id evalId) ∧ a.evaluations = [] ∧ a.terminal = []

/-! ### What the transitions append -/

section Appends

variable {Outcome : Type} {host : Host Outcome} {p p' : Store} {id : StudyId}

private theorem terminalMarks_append (l l' : List Study) : terminalMarks l (l ++ l') = [] := by
  induction l with
  | nil => cases l' <;> rfl
  | cons s t ih =>
    simp only [List.cons_append, terminalMarks, ih, List.append_nil]
    split
    · rename_i h
      simp [h]
    · rfl

private theorem register_under {spec : StudySpec} (h : p.register host id spec = .ok p') :
    p.study id = none ∧ (appended p p').Plain id ∧ ∀ st, (appended p p').Ordered st := by
  unfold Store.register at h
  split at h
  · cases h
  rename_i hvalid
  have hv : spec.Valid := (validate_ok_iff_valid spec).mp hvalid
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hnone
  refine ⟨hnone, ?_⟩
  split at h
  · cases h
    simp [Appended.Plain, Appended.Under, Appended.Ordered, appended, terminalMarks_append,
      Study.registered, hv]
  split at h
  · cases h
  split at h
  · cases h
  · cases h
    simp [Appended.Plain, Appended.Under, Appended.Ordered, appended, terminalMarks_append,
      Study.registered, hv]

private theorem enroll_under {unit : UnitId} {data : EnrollmentData} {ticket : Ticket}
    {e : Enrollment} (h : p.enroll host id unit data ticket = .ok (e, p')) :
    (appended p p').Plain id := by
  revert h
  simp only [Store.enroll]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [Appended.Plain, Appended.Under, appended, terminalMarks_self]

private theorem score_under {unit : UnitId} {arm : Option Arm} {value : Rat}
    (h : p.score host id unit arm value = .ok p') :
    (appended p p').Plain id ∧ ∀ st, (appended p p').Ordered st := by
  revert h
  simp only [Store.score]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [Appended.Plain, Appended.Under, Appended.Ordered, appended, terminalMarks_self]

/-- An enrollment appends one enrollment row, with the count of the study's
enrollments as its ordinal, and no admission or evaluation. -/
private theorem enroll_appended {unit : UnitId} {data : EnrollmentData} {ticket : Ticket}
    {e : Enrollment} (h : p.enroll host id unit data ticket = .ok (e, p')) :
    (appended p p').enrollments = [(id, e)] ∧ e.ordinal = (p.enrollments id).length ∧
      (appended p p').admissions = [] ∧ (appended p p').evaluations = [] := by
  revert h
  simp only [Store.enroll]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [appended]

/-- An admission appends no enrollment or evaluation and at most one
admission row, with the count of the study's admissions as its position. -/
private theorem admit_appended {unit : UnitId} {r : Option String}
    (h : p.admit host id unit = .ok (r, p')) :
    (appended p p').enrollments = [] ∧ (appended p p').evaluations = [] ∧
      ((appended p p').admissions = [] ∨
        (appended p p').admissions = [(id, ⟨(p.admissions id).length, unit⟩)]) := by
  revert h
  simp only [Store.admit]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [appended]

private theorem admit_under {unit : UnitId} {r : Option String}
    (h : p.admit host id unit = .ok (r, p')) : (appended p p').Plain id := by
  revert h
  simp only [Store.admit]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [Appended.Plain, Appended.Under, appended, terminalMarks_self]

private theorem evaluate_appended {q : Store} {s : Study} (hq : q.studies = [s])
    {verdicts : List Verdict} {evalId : EvaluationId} {e : Evaluation}
    (h : q.evaluate host s.id verdicts evalId = .ok (e, p')) :
    e.id = evalId ∧ e.verdicts = verdicts ∧
      (∃ n ev, e.decision = q.decisionOf s n ev verdicts) ∧
      appended q p' = ⟨[], [], [], [], [], [(s.id, e)], [],
        if s.terminalEvaluation = none ∧ e.decision ≠ .continue then [(s.id, evalId)] else []⟩ := by
  have hstudy : q.study s.id = some s := by simp [Store.study, hq]
  unfold Store.evaluate at h
  rw [hstudy] at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hmark
    cases h
    refine ⟨rfl, rfl, ⟨_, _, rfl⟩, ?_⟩
    rw [ite_eq_left hmark]
    simp [appended, Store.markTerminal, hq, terminalMarks, hmark.1]
  · rename_i hmark
    cases h
    refine ⟨rfl, rfl, ⟨_, _, rfl⟩, ?_⟩
    rw [ite_eq_right hmark]
    simp [appended, hq, terminalMarks_self]

/-- What an evaluation of a load appends: the row with the given identity and
verdicts, decided as the terminal evaluation of the study when it is stored
and by the specification otherwise, and the terminal mark when the study
first decides other than `continue`. -/
private theorem evaluate_appended_eq {st : Store} {s : Study} {scores : List Score}
    {exclusions : List Exclusion} {verdicts : List Verdict} {evalId : EvaluationId}
    {e : Evaluation}
    (h : (studyRows st s scores exclusions).evaluate host s.id verdicts evalId = .ok (e, p')) :
    e.id = evalId ∧ e.verdicts = verdicts ∧
      (∃ n ev, e.decision =
        match s.terminalEvaluation.bind fun t =>
            (st.evaluations s.id).find? fun x => Decidable.decide (x.id = t) with
        | some t => t.decision
        | none => s.specification.decide n ev verdicts) ∧
      appended (studyRows st s scores exclusions) p' =
        ⟨[], [], [], [], [], [(s.id, e)], [],
          if s.terminalEvaluation = none ∧ e.decision ≠ .continue then [(s.id, evalId)] else []⟩ := by
  have heval : (studyRows st s scores exclusions).evaluation = fun t =>
      (st.evaluations s.id).find? fun x => Decidable.decide (x.id = t) := by
    funext t
    simp only [Store.evaluation, studyRows, List.find?_map, Option.map_map]
    exact Option.map_id'
  obtain ⟨hid, hv, ⟨n, ev, hdec⟩, happ⟩ := evaluate_appended rfl h
  rw [decisionOf, heval] at hdec
  exact ⟨hid, hv, ⟨n, ev, hdec⟩, happ⟩

end Appends

/-! ### The order of the appended rows -/

section Ordered

variable {Outcome : Type} {host : Host Outcome} {st p p' : Store} {s : Study}

private theorem rowsOf_pair {α : Type} (id : StudyId) (l : List α) :
    rowsOf (l.map (id, ·)) id = l := by
  unfold rowsOf
  induction l with
  | nil => rfl
  | cons a t ih => simpa using ih

/-- An enrollment on a load of a study of a store with the invariant appends
its row in order: the ordinals of the study's enrollments are those below
their count. -/
private theorem enroll_ordered {unit : UnitId} {data : EnrollmentData} {ticket : Ticket}
    {e : Enrollment} (hst : st.Invariant) (hp : st.LoadsStudy s p)
    (h : p.enroll host s.id unit data ticket = .ok (e, p')) : (appended p p').Ordered st := by
  obtain ⟨henr, hord, hadm, hev⟩ := enroll_appended h
  obtain ⟨-, scores, exclusions, -, -, rfl⟩ := hp
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [henr] at hx ⊢
    cases List.mem_singleton.mp hx
    refine ⟨rfl, fun e' he' => ?_⟩
    have hmem : e'.ordinal ∈ (st.enrollments s.id).map Enrollment.ordinal :=
      List.mem_map_of_mem he'
    rw [hst.enrollmentsDense s.id] at hmem
    rw [hord, show (studyRows st s scores exclusions).enrollments s.id = st.enrollments s.id from
      rowsOf_pair _ _]
    exact List.mem_range.mp hmem
  · rw [hadm] at hx
    cases hx
  · rw [hev] at hx
    cases hx

/-- An admission on a load of a study of a store with the invariant appends
its row in order: the positions of the study's admissions are those below
their count. -/
private theorem admit_ordered {unit : UnitId} {r : Option String} (hst : st.Invariant)
    (hp : st.LoadsStudy s p) (h : p.admit host s.id unit = .ok (r, p')) :
    (appended p p').Ordered st := by
  obtain ⟨henr, hev, hadm⟩ := admit_appended h
  obtain ⟨-, scores, exclusions, -, -, rfl⟩ := hp
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [henr] at hx
    cases hx
  · rcases hadm with hadm | hadm
    · rw [hadm] at hx
      cases hx
    · rw [hadm] at hx ⊢
      cases List.mem_singleton.mp hx
      refine ⟨rfl, fun a ha => ?_⟩
      have hmem : a.position ∈ (acceptedPrefix (st.admissions s.id)).map Admission.position :=
        List.mem_map_of_mem ((mem_acceptedPrefix _ _).mpr ha)
      rw [hst.admissionsDense s.id] at hmem
      show a.position < ((studyRows st s scores exclusions).admissions s.id).length
      rw [show (studyRows st s scores exclusions).admissions s.id = st.admissions s.id from
        rowsOf_pair _ _]
      exact List.mem_range.mp hmem
  · rw [hev] at hx
    cases hx

/-- An evaluation of a store with the invariant has a prefix length beyond
those of the study's evaluations: none exceeds the count of the accepted
prefix, and none has it. -/
private theorem evaluate_prefix {verdicts : List Verdict} {evalId : EvaluationId}
    {e : Evaluation} (hst : st.Invariant) (hs : st.study s.id = some s)
    (h : st.evaluate host s.id verdicts evalId = .ok (e, p')) :
    ∀ e' ∈ st.evaluations s.id, e'.prefixLength < e.prefixLength := by
  unfold Store.evaluate at h
  rw [hs] at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hany
  have hlen : e.prefixLength = (inputs st s).length := by
    split at h <;> (cases h; rfl)
  intro e' he'
  have hle := (hst.evaluationsPrefix s (Store.study_eq_some hs).1 e' he').1
  have hne : e'.prefixLength ≠ (inputs st s).length := fun heq =>
    hany (List.any_eq_true.mpr ⟨e', he', by simpa using heq⟩)
  omega

/-- An evaluation of ordered verdicts on a load of a study of a store with
the invariant appends its row in order: under an identity new to the store
it is the evaluation of the store. -/
private theorem evaluate_ordered {verdicts : List Verdict} {evalId : EvaluationId}
    {e : Evaluation} (hst : st.Invariant) (hp : st.LoadsStudy s p)
    (hsorted : verdicts.Pairwise fun u v => u.name ≤ v.name)
    (h : p.evaluate host s.id verdicts evalId = .ok (e, p')) : (appended p p').Ordered st := by
  have hload := hp
  obtain ⟨hs, scores, exclusions, -, -, rfl⟩ := hp
  obtain ⟨-, hverdicts, -, happ⟩ := evaluate_appended_eq h
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [happ] at hx
    cases hx
  · rw [happ] at hx
    cases hx
  · rw [happ] at hx ⊢
    cases List.mem_singleton.mp hx
    refine ⟨rfl, hverdicts ▸ hsorted, fun hfresh => ?_⟩
    have hc : st.Commits (studyRows st s scores exclusions) p'
        ((appended (studyRows st s scores exclusions) p').apply st) := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, rfl⟩
      · rw [happ] at hx
        cases hx
      · rw [happ] at hx
        cases List.mem_singleton.mp hx
        exact hfresh
    exact evaluate_prefix hst hs (hc.evaluate hst hload h)

end Ordered

/-! ### Rebuilt stores -/

private theorem failing_eq_of {st st' : Store} {id : StudyId} (e : Evaluation)
    (hs : (st'.study id).bind Study.terminalEvaluation =
      (st.study id).bind Study.terminalEvaluation)
    (he : st'.evaluations id = st.evaluations id) : st'.failing id e = st.failing id e := by
  unfold failing terminalVerdicts
  rw [hs, he]

/-- Appending rows other than evaluations, and studies without a terminal
evaluation, keeps a store rebuilt. -/
private theorem Rebuilt.apply_plain {st : Store} {a : Appended} (hst : st.Rebuilt)
    (hev : a.evaluations = []) (hterm : a.terminal = [])
    (hstudies : ∀ x ∈ a.studies, x.terminalEvaluation = none) : (a.apply st).Rebuilt := by
  intro r hr
  simp only [Appended.apply, hev, hterm, List.foldl_nil, List.append_nil] at hr ⊢
  refine (hst r hr).trans (congrArg _ (Eq.symm ?_))
  apply failing_eq_of
  · simp only [Store.study, List.find?_append]
    cases hfind : st.studies.find? fun s => Decidable.decide (s.id = r.1) with
    | some x => rfl
    | none =>
      cases hfind' : a.studies.find? fun s => Decidable.decide (s.id = r.1) with
      | none => rfl
      | some x => exact hstudies x (List.mem_of_find?_eq_some hfind')
  · rfl

private theorem decide_rebuilt (spec : StudySpec) (n : Nat) (ev : Rat) (verdicts : List Verdict) :
    spec.decide n ev verdicts =
      Decision.ofLabel (spec.decide n ev verdicts).toLabel (failingOf verdicts) := by
  cases hd : spec.decide n ev verdicts with
  | vetoed names =>
    have := ((decide_vetoed_iff _ _ _ _ _ _ _).mp hd).2.2
    rw [this]
    rfl
  | _ => rfl

private theorem study_markTerminal (st : Store) (sid id : StudyId) (evalId : EvaluationId) :
    (st.markTerminal sid evalId).study id = (st.study id).map fun x =>
      if x.id = sid then { x with status := .terminal, terminalEvaluation := some evalId }
      else x := by
  unfold Store.study Store.markTerminal
  rw [List.find?_map]
  congr 2
  funext x
  simp only [Function.comp]
  split <;> rfl

/-- A store with one more evaluation, decided as a load of its settled study
decides it, and the study terminal with it when it first decides other than
`continue`, is rebuilt. -/
private theorem Rebuilt.of_evaluation {st : Store} (hst : st.Rebuilt) (hsettled : st.Settled)
    {s : Study} (hs : st.study s.id = some s) {e : Evaluation}
    (hfresh : st.evaluation e.id = none) {n : Nat} {ev : Rat}
    (hdec : e.decision =
      match s.terminalEvaluation.bind fun t =>
          (st.evaluations s.id).find? fun x => Decidable.decide (x.id = t) with
      | some t => t.decision
      | none => s.specification.decide n ev e.verdicts)
    {N : Store} (hrows : N.evaluationRows = st.evaluationRows ++ [(s.id, e)])
    (hstudy : ∀ id, (N.study id).bind Study.terminalEvaluation =
      if (s.terminalEvaluation = none ∧ e.decision ≠ .continue) ∧ id = s.id then some e.id
      else (st.study id).bind Study.terminalEvaluation) : N.Rebuilt := by
  have hsmem := (Store.study_eq_some hs).1
  have hfresh' : ∀ x ∈ st.evaluations s.id, x.id ≠ e.id := fun x hx =>
    Store.evaluation_eq_none.mp hfresh s.id x ((mem_rowsOf _ _ _).mp hx)
  have hset := hsettled s hsmem
  have hevals : ∀ id, N.evaluations id = st.evaluations id ++ if s.id = id then [e] else [] := by
    intro id
    unfold Store.evaluations
    rw [hrows]
    exact rowsOf_append _ _ _
  have hterminal : ∀ t, s.terminalEvaluation = some t →
      ∃ t' ∈ st.evaluations s.id, t'.id = t ∧
        (st.evaluations s.id).find? (fun x => Decidable.decide (x.id = t)) = some t' ∧
        N.terminalVerdicts s.id t = t'.verdicts ∧ st.terminalVerdicts s.id t = t'.verdicts ∧
        (N.study s.id).bind Study.terminalEvaluation = some t := by
    intro t ht
    rw [ht] at hset
    obtain ⟨x, hx, hxt⟩ := hset
    have hNs : (N.study s.id).bind Study.terminalEvaluation = some t := by
      rw [hstudy, ite_eq_right (fun h => by rw [ht] at h; cases h.1.1), hs]
      exact ht
    cases hfind : (st.evaluations s.id).find? fun x => Decidable.decide (x.id = t) with
    | none => exact absurd hxt (by simpa using List.find?_eq_none.mp hfind x hx)
    | some t' =>
      refine ⟨t', List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind, rfl,
        ?_, ?_, hNs⟩
      · simp only [terminalVerdicts, hevals, List.find?_append, hfind, Option.some_or]
      · simp only [terminalVerdicts, hfind]
  intro r hr
  rw [hrows] at hr
  rcases List.mem_append.mp hr with hr | hr
  · by_cases hid : r.1 = s.id
    · have hmem : r.2 ∈ st.evaluations s.id := (mem_rowsOf _ _ _).mpr (hid ▸ hr)
      cases ht : s.terminalEvaluation with
      | none =>
        rw [ht] at hset
        exact (hst r hr).trans (ofLabel_congr _ _ fun hv => absurd hv (hset r.2 hmem))
      | some t =>
        obtain ⟨t', -, -, -, hnew, hold, hNs⟩ := hterminal t ht
        refine (hst r hr).trans (congrArg _ ?_)
        rw [hid]
        simp only [failing, hNs, hs, Option.bind_some, ht, hnew, hold]
    · refine (hst r hr).trans (congrArg _ (failing_eq_of r.2 ?_ ?_).symm)
      · rw [hstudy, ite_eq_right fun h => hid h.2]
      · rw [hevals, ite_eq_right (Ne.symm hid), List.append_nil]
  · simp only [List.mem_singleton] at hr
    subst hr
    cases ht : s.terminalEvaluation with
    | none =>
      rw [ht] at hdec
      by_cases hcont : e.decision = .continue
      · rw [hcont]
        rfl
      · have hNs : (N.study s.id).bind Study.terminalEvaluation = some e.id := by
          rw [hstudy, ite_eq_left ⟨⟨ht, hcont⟩, rfl⟩]
        simp only [failing, hNs, ite_true]
        rw [hdec]
        exact decide_rebuilt _ _ _ _
    | some t =>
      obtain ⟨t', ht'mem, ht'id, hfind, hnew, -, hNs⟩ := hterminal t ht
      rw [ht] at hdec
      simp only [Option.bind_some, hfind] at hdec
      have hne : t ≠ e.id := fun h => hfresh' t' ht'mem (ht'id.trans h)
      simp only [failing, hNs, ite_eq_right hne, hnew]
      rw [hdec]
      have := hst (s.id, t') ((mem_rowsOf _ _ _).mp ht'mem)
      simp only [failing, hs, Option.bind_some, ht, ht'id, ite_true] at this
      exact this

/-- Appending the evaluation a load of a settled study decides, and marking
the study terminal when it first decides other than `continue`, keeps a
store rebuilt. -/
private theorem Rebuilt.apply_evaluation {st : Store} (hst : st.Rebuilt) (hsettled : st.Settled)
    {s : Study} (hs : st.study s.id = some s) {e : Evaluation}
    (hfresh : st.evaluation e.id = none) {n : Nat} {ev : Rat}
    (hdec : e.decision =
      match s.terminalEvaluation.bind fun t =>
          (st.evaluations s.id).find? fun x => Decidable.decide (x.id = t) with
      | some t => t.decision
      | none => s.specification.decide n ev e.verdicts) :
    (Appended.apply ⟨[], [], [], [], [], [(s.id, e)], [],
      if s.terminalEvaluation = none ∧ e.decision ≠ .continue then [(s.id, e.id)] else []⟩
      st).Rebuilt := by
  apply Rebuilt.of_evaluation hst hsettled hs hfresh hdec
  · split <;> rfl
  · intro id
    by_cases hmark : s.terminalEvaluation = none ∧ e.decision ≠ .continue
    · simp only [Appended.apply, ite_eq_left hmark, List.foldl_cons, List.foldl_nil,
        List.append_nil, study_markTerminal]
      show ((st.study id).map _).bind _ = _
      by_cases hid : id = s.id
      · subst hid
        simp [hs, hmark]
      · rw [ite_eq_right fun h => hid h.2]
        cases hx : st.study id with
        | none => rfl
        | some x =>
          have : x.id ≠ s.id := fun h => hid ((Store.study_eq_some hx).2.symm.trans h)
          simp [this]
    · simp only [Appended.apply, ite_eq_right hmark, List.foldl_nil, List.append_nil]
      rw [ite_eq_right fun h => hmark h.1]
      rfl

/-! ### Runs and loads -/

namespace SqlContract

variable {B : Storage m Error} {sql : SqlBackend m}

section Loads

variable (h : SqlContract B sql)
include h

private theorem bind_ok {α β : Type} {x : m α} {f : α → m β} {d d' : B.State} {b : β}
    (hrun : B.Runs (x >>= f) d (.ok b) d') :
    ∃ a d₁, B.Runs x d (.ok a) d₁ ∧ B.Runs (f a) d₁ (.ok b) d' := by
  rcases h.runBind x f d _ d' hrun with h₁ | ⟨e, -, he⟩
  · exact h₁
  · cases he

private theorem pure_ok {α : Type} {a b : α} {d d' : B.State}
    (hrun : B.Runs (pure a : m α) d (.ok b) d') : b = a ∧ B.view d' = B.view d := by
  obtain ⟨hr, hv⟩ := h.runPure a d _ d' hrun
  cases hr
  exact ⟨rfl, hv⟩

private theorem throw_ok {α : Type} {e : Error} {a : α} {d d' : B.State}
    (hrun : B.Runs (throw e : m α) d (.ok a) d') : False :=
  h.runThrow e d _ d' hrun a rfl

private theorem ofExcept_ok {α : Type} {x : Except Error α} {a : α} {d d' : B.State}
    (hrun : B.Runs (MonadExcept.ofExcept x : m α) d (.ok a) d') :
    x = .ok a ∧ B.view d' = B.view d := by
  cases x with
  | ok b =>
    obtain ⟨rfl, hv⟩ := h.pure_ok hrun
    exact ⟨rfl, hv⟩
  | error e => exact (h.throw_ok hrun).elim

/-- A load of a study through the selects leaves the store as it is and
returns a load of the study stored under the identity, or nothing when none
is stored. -/
theorem loadStudyWith_sound {s : sql.Session} {id : StudyId} {d d' : B.State} {p : Option Store}
    (hrun : B.Runs (loadStudyWith (sql.ops s) id) d (.ok p) d') :
    B.view d' = B.view d ∧
      match p with
      | none => (B.view d).study (B.key id) = none
      | some p => ∃ x, x.id = B.key id ∧ (B.view d).LoadsStudy x p := by
  unfold loadStudyWith at hrun
  obtain ⟨row, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨hv, hrow⟩ := h.selectStudy s _ _ _ _ hq
  cases row with
  | none =>
    obtain ⟨rfl, hv'⟩ := h.pure_ok hrun
    exact ⟨hv'.trans hv, hrow⟩
  | some row =>
    obtain ⟨study, d₂, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hstudy, hv'⟩ := h.ofExcept_ok hq
    have hstudy : (B.view d).study (B.key id) = some study := hrow study hstudy
    replace hv := hv'.trans hv
    obtain ⟨enrollments, d₃, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hv', henr⟩ := h.selectEnrollments s _ _ _ _ hq
    rw [hv] at henr
    replace hv := hv'.trans hv
    obtain ⟨scores, d₄, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hv', hsco⟩ := h.selectScores s _ _ _ _ hq
    rw [hv] at hsco
    replace hv := hv'.trans hv
    obtain ⟨admissions, d₅, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hv', hadm⟩ := h.selectAdmissions s _ _ _ _ hq
    rw [hv] at hadm
    replace hv := hv'.trans hv
    obtain ⟨exclusions, d₆, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hv', hexc⟩ := h.selectExclusions s _ _ _ _ hq
    rw [hv] at hexc
    replace hv := hv'.trans hv
    obtain ⟨evaluations, d₇, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hv', hevr⟩ := h.selectEvaluations s _ _ _ _ hq
    rw [hv] at hevr
    replace hv := hv'.trans hv
    obtain ⟨components, d₈, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hv', hcom⟩ := h.selectEvaluationComponents s _ _ _ _ hq
    rw [hv] at hcom
    replace hv := hv'.trans hv
    obtain ⟨verdicts, d₉, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hv', hjoin, hver⟩ := h.selectVerdicts s _ _ _ _ hq
    rw [hv] at hjoin hver
    replace hv := hv'.trans hv
    obtain ⟨hstore, hv'⟩ := h.ofExcept_ok hrun
    replace hv := hv'.trans hv
    cases hst : storeOfRows study enrollments scores admissions exclusions evaluations components
        verdicts with
    | error e => rw [hst] at hstore; cases hstore
    | ok st =>
      rw [hst] at hstore
      cases hstore
      rw [storeOfRows_eq] at hst
      obtain ⟨es, hes, hst⟩ := except_bind.mp hst
      obtain ⟨ss, hss, hst⟩ := except_bind.mp hst
      obtain ⟨as, has, hst⟩ := except_bind.mp hst
      obtain ⟨tf, htf, hst⟩ := except_bind.mp hst
      obtain ⟨evs, hevs, hst⟩ := except_bind.mp hst
      cases hst
      have hsid : study.id = B.key id := (Store.study_eq_some hstudy).2
      have hes := henr es hes
      have has := hadm as has
      have hevs := evaluations_loaded (h.rebuilt d) hstudy hcom hjoin hver htf evaluations.toList
        evs _ (fun _ he => he) hevs hevr
      subst hes has hevs
      refine ⟨hv, study, hsid, ?_, ss, exclusions.toList.map exclusionOfRow, ?_, ?_, ?_⟩
      · rw [hsid]
        exact hstudy
      · rw [hsid]
        exact hsco ss hss
      · rw [hsid]
        exact hexc
      · simp only [studyRows, hsid]
        rfl

/-- A load refusing an unknown study leaves the store as it is and returns
a load of the study stored under the identity. -/
theorem loadWith_sound {s : sql.Session} {id : StudyId} {d d' : B.State} {p : Store}
    (hrun : B.Runs (loadWith (sql.ops s) id) d (.ok p) d') :
    B.view d' = B.view d ∧ ∃ x, x.id = B.key id ∧ (B.view d).LoadsStudy x p := by
  unfold loadWith at hrun
  obtain ⟨st, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨hv, hst⟩ := h.loadStudyWith_sound hq
  cases st with
  | none => exact (h.throw_ok hrun).elim
  | some st =>
    obtain ⟨rfl, hv'⟩ := h.pure_ok hrun
    exact ⟨hv'.trans hv, hst⟩

private theorem loadAccountWith_sound {s : sql.Session} {account : Option AccountId}
    {d d' : B.State} {p : Store}
    (hrun : B.Runs (loadAccountWith (sql.ops s) account) d (.ok p) d')
    (hlocked : ∀ a, account = some a → ((B.view d).budget a).isSome) :
    B.view d' = B.view d ∧ (B.view d).LoadsAccount account p := by
  unfold loadAccountWith at hrun
  cases account with
  | none =>
    obtain ⟨rfl, hv⟩ := h.pure_ok hrun
    exact ⟨hv, rfl⟩
  | some a =>
    obtain ⟨budget, d₁, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hv, hbudget⟩ := h.selectBudget s _ _ _ _ hq
    obtain ⟨budgets, d₂, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hbudgets, hv'⟩ := h.ofExcept_ok hq
    replace hv := hv'.trans hv
    obtain ⟨charges, d₃, hq, hrun⟩ := h.bind_ok hrun
    unfold loadChargesWith at hq
    obtain ⟨rows, d₄, hq, hq'⟩ := h.bind_ok hq
    obtain ⟨hv', hrows⟩ := h.selectAccountCharges s _ _ _ _ hq
    rw [hv] at hrows
    replace hv := hv'.trans hv
    obtain ⟨hcharges, hv'⟩ := h.ofExcept_ok hq'
    replace hv := hv'.trans hv
    obtain ⟨rfl, hv'⟩ := h.pure_ok hrun
    replace hv := hv'.trans hv
    refine ⟨hv, ?_⟩
    have hsome := hlocked a rfl
    cases budget with
    | none =>
      rw [show (B.view d).budget a = none from hbudget] at hsome
      cases hsome
    | some b =>
      dsimp only at hbudgets hbudget
      cases hb : budgetOf b.val.id b.val.boundNumerator b.val.boundDenominator with
      | error e => rw [hb] at hbudgets; cases hbudgets
      | ok x =>
        rw [hb] at hbudgets
        cases hbudgets
        have hx : (B.view d).budget a = some x := hbudget x hb
        simp only [LoadsAccount, hx]
        exact ⟨charges, hrows charges hcharges, rfl⟩

/-- The load of a registration leaves the store as it is and returns a load
of the account when no study is stored under the identity, and that study
otherwise, which `Store.register` refuses. -/
theorem loadRegistrationWith_sound {s : sql.Session} {id : StudyId}
    {account : Option AccountId} {d d' : B.State} {p : Store}
    (hrun : B.Runs (loadRegistrationWith (sql.ops s) id account) d (.ok p) d') :
    B.view d' = B.view d ∧
      (((B.view d).study (B.key id) = none ∧ (B.view d).LoadsAccount account p) ∨
        ∃ x, (B.view d).study (B.key id) = some x ∧
          p = { Store.initial [] with studies := [x] }) := by
  unfold loadRegistrationWith at hrun
  obtain ⟨locked, d₁, hq, hrun⟩ := h.bind_ok hrun
  have hlock : B.view d₁ = B.view d ∧ (locked = none ∨ locked = account) ∧
      (∀ a, locked = some a → ((B.view d).budget a).isSome) ∧
      (locked = none → ∀ a, account = some a → (B.view d).budget a = none) := by
    unfold lockAccountWith at hq
    cases account with
    | none =>
      obtain ⟨rfl, hv⟩ := h.pure_ok hq
      exact ⟨hv, Or.inl rfl, fun _ ha => (nomatch ha), fun _ _ ha => (nomatch ha)⟩
    | some a =>
      obtain ⟨row, d₀, hq, hq'⟩ := h.bind_ok hq
      obtain ⟨hv, hrow⟩ := h.lockBudget s _ _ _ _ hq
      obtain ⟨rfl, hv'⟩ := h.pure_ok hq'
      refine ⟨hv'.trans hv, ?_, ?_, ?_⟩
      · cases row <;> simp
      · intro a' ha'
        cases row with
        | none => cases ha'
        | some r =>
          cases ha'
          exact hrow.symm
      · intro hnone a' ha'
        cases ha'
        cases row with
        | none => exact Option.not_isSome_iff_eq_none.mp (by rw [← hrow]; simp)
        | some r => cases hnone
  obtain ⟨hv, hcases, hsome, hnone⟩ := hlock
  obtain ⟨row, d₂, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨hv', hrow⟩ := h.selectStudy s _ _ _ _ hq
  rw [hv] at hrow
  replace hv := hv'.trans hv
  cases row with
  | some row =>
    obtain ⟨study, d₃, hq, hrun⟩ := h.bind_ok hrun
    obtain ⟨hstudy, hv'⟩ := h.ofExcept_ok hq
    obtain ⟨rfl, hv''⟩ := h.pure_ok hrun
    exact ⟨hv''.trans (hv'.trans hv), Or.inr ⟨study, hrow study hstudy, rfl⟩⟩
  | none =>
    obtain ⟨hv', hp⟩ := h.loadAccountWith_sound hrun (by rw [hv]; exact hsome)
    rw [hv] at hp
    refine ⟨hv'.trans hv, Or.inl ⟨hrow, ?_⟩⟩
    rcases hcases with rfl | rfl
    · cases account with
      | none => exact hp
      | some a =>
        have hp : p = Store.initial [] := hp
        simp only [LoadsAccount, hnone rfl a rfl]
        exact hp
    · exact hp

end Loads

section Writes

variable (h : SqlContract B sql)
include h

private theorem writeStudyWith_ok {s : sql.Session} {x : Study} {d d' : B.State}
    (hrun : B.Runs (writeStudyWith (sql.ops s) x) d (.ok ()) d') (hkey : B.key x.id = x.id)
    (hactive : x.status = .active) (hterminal : x.terminalEvaluation = none)
    (hvalid : x.specification.Valid) :
    (B.view d).erased.study x.id = none ∧
      (B.view d').erased = { (B.view d).erased with
        studies := (B.view d).erased.studies ++ [x] } := by
  unfold writeStudyWith at hrun
  obtain ⟨c, d₁, hq, hrun⟩ := h.bind_ok hrun
  split at hrun
  · exact (h.throw_ok hrun).elim
  · split at hrun
    · rename_i h1
      obtain ⟨-, hv⟩ := h.pure_ok hrun
      obtain ⟨hfresh, happ⟩ := h.insertStudy s _ _ _ _ hq (eq_of_beq h1)
      have hdecode := studyOfRow_studyParams_total x hvalid
      have happ := happ _ x (by rw [hactive, hterminal]; rfl) hdecode
      rw [hv]
      exact ⟨hkey ▸ hfresh, happ.trans (by rw [show B.key ⟨(studyParams x).id⟩ = x.id from hkey]; rfl)⟩
    · exact (h.throw_ok hrun).elim

private theorem writeChargeWith_ok {s : sql.Session} {x : ErrorBudgetCharge} {d d' : B.State}
    (hrun : B.Runs (writeChargeWith (sql.ops s) x) d (.ok ()) d') (hkey : B.key x.study = x.study) :
    (B.view d').erased = { (B.view d).erased with
      errorBudgetCharges := (B.view d).erased.errorBudgetCharges ++ [x] } := by
  unfold writeChargeWith at hrun
  obtain ⟨_, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨-, hv₁⟩ := h.ofExcept_ok hq
  obtain ⟨c, d₂, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨-, hv⟩ := h.pure_ok hrun
  have happ := h.insertCharge s _ _ _ _ hq x (chargeOf_chargeParams x)
  rw [hv, happ, hv₁, show B.key ⟨(chargeParams x).studyId⟩ = x.study from hkey]
  rfl

private theorem writeEnrollmentWith_ok {s : sql.Session} {id : StudyId} {x : Enrollment}
    {d d' : B.State} (hrun : B.Runs (writeEnrollmentWith (sql.ops s) id x) d (.ok ()) d')
    (hkey : B.key id = id) (hlast : ∀ e ∈ (B.view d).enrollments id, e.ordinal < x.ordinal) :
    (B.view d').erased = { (B.view d).erased with
      enrollmentRows := (B.view d).erased.enrollmentRows ++ [(id, x)] } := by
  unfold writeEnrollmentWith at hrun
  obtain ⟨params, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨hparams, hv₁⟩ := h.ofExcept_ok hq
  obtain ⟨c, d₂, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨-, hv⟩ := h.pure_ok hrun
  obtain ⟨row, hrow, hdecode⟩ := enrollmentOfRow_enrollmentParams hparams
  have happ := h.insertEnrollment s _ _ _ _ hq row x hrow hdecode (by
    rw [hv₁, enrollmentParams_studyId hparams, show B.key ⟨id.value⟩ = id from hkey]
    exact hlast)
  rw [hv, happ, hv₁, enrollmentParams_studyId hparams, show B.key ⟨id.value⟩ = id from hkey]
  rfl

private theorem writeScoreWith_ok {s : sql.Session} {id : StudyId} {x : Score} {d d' : B.State}
    (hrun : B.Runs (writeScoreWith (sql.ops s) id x) d (.ok ()) d') (hkey : B.key id = id) :
    (B.view d').erased = { (B.view d).erased with
      scoreRows := (B.view d).erased.scoreRows ++ [(id, x)] } := by
  unfold writeScoreWith at hrun
  obtain ⟨_, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨-, hv₁⟩ := h.ofExcept_ok hq
  obtain ⟨c, d₂, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨-, hv⟩ := h.pure_ok hrun
  have happ := h.insertScore s _ _ _ _ hq _ x rfl (scoreOfRow_scoreParams id x)
  rw [hv, happ, hv₁, show B.key ⟨(scoreParams id x).studyId⟩ = id from hkey]
  rfl

private theorem writeAdmissionWith_ok {s : sql.Session} {id : StudyId} {x : Admission}
    {d d' : B.State} (hrun : B.Runs (writeAdmissionWith (sql.ops s) id x) d (.ok ()) d')
    (hkey : B.key id = id) (hlast : ∀ a ∈ (B.view d).admissions id, a.position < x.position) :
    (B.view d').erased = { (B.view d).erased with
      admissionRows := (B.view d).erased.admissionRows ++ [(id, x)] } := by
  unfold writeAdmissionWith at hrun
  obtain ⟨params, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨hparams, hv₁⟩ := h.ofExcept_ok hq
  obtain ⟨c, d₂, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨-, hv⟩ := h.pure_ok hrun
  obtain ⟨row, hrow, hdecode⟩ := admissionOfRow_admissionParams hparams
  have happ := h.insertAdmission s _ _ _ _ hq row x hrow hdecode (by
    rw [hv₁, admissionParams_studyId hparams, show B.key ⟨id.value⟩ = id from hkey]
    exact hlast)
  rw [hv, happ, hv₁, admissionParams_studyId hparams, show B.key ⟨id.value⟩ = id from hkey]
  rfl

private theorem writeExclusionWith_ok {s : sql.Session} {id : StudyId} {x : Exclusion}
    {d d' : B.State} (hrun : B.Runs (writeExclusionWith (sql.ops s) id x) d (.ok ()) d')
    (hkey : B.key id = id) :
    (B.view d').erased = { (B.view d).erased with
      exclusionRows := (B.view d).erased.exclusionRows ++ [(id, x)] } := by
  unfold writeExclusionWith at hrun
  obtain ⟨c, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨-, hv⟩ := h.pure_ok hrun
  have happ := h.insertExclusion s _ _ _ _ hq
  rw [hv, happ, show B.key ⟨(exclusionParams id x).studyId⟩ = id from hkey]
  rfl

private theorem writeTerminalWith_ok {s : sql.Session} {id : StudyId} {e : EvaluationId}
    {d d' : B.State} (hrun : B.Runs (writeTerminalWith (sql.ops s) id e) d (.ok ()) d')
    (hkey : B.key id = id) (hekey : B.evaluationKey e = e) :
    (B.view d').erased = (B.view d).erased.markTerminal id e := by
  unfold writeTerminalWith at hrun
  obtain ⟨c, d₁, hq, hrun⟩ := h.bind_ok hrun
  split at hrun
  · rename_i h1
    obtain ⟨-, hv⟩ := h.pure_ok hrun
    have happ := h.markTerminal s _ _ _ _ hq (eq_of_beq h1)
    rw [hv, happ, show B.key ⟨id.value⟩ = id from hkey,
      show B.evaluationKey ⟨e.value⟩ = e from hekey]
  · exact (h.throw_ok hrun).elim

omit [MonadExcept Error m] [TicketSource m] h in
private theorem forM_cons_eq {α : Type} (f : α → m Unit) (x : α) (l : List α) :
    (x :: l).forM f = f x >>= fun _ => l.forM f :=
  rfl

/-- A loop whose writes each append one row to a relation appends the rows,
each under what its write requires of the store before it. -/
private theorem forM_append {α β : Type} {f : α → m Unit} (get : Store → List β)
    (set : Store → List β → Store) (g : α → β) (P : α → Prop) (Q : α → Store → Prop)
    (hget : ∀ st l, get (set st l) = l) (hset : ∀ st l l', set (set st l) l' = set st l')
    (hid : ∀ st, set st (get st) = st)
    (hmono : ∀ x st l, Q x (set st (get st ++ l)) → Q x st)
    (hf : ∀ x d d', P x → B.Runs (f x) d (.ok ()) d' →
      Q x (B.view d).erased ∧
        (B.view d').erased = set (B.view d).erased (get (B.view d).erased ++ [g x])) :
    ∀ (l : List α) (d d' : B.State), (∀ x ∈ l, P x) → B.Runs (l.forM f) d (.ok ()) d' →
      (∀ x ∈ l, Q x (B.view d).erased) ∧
        (B.view d').erased = set (B.view d).erased (get (B.view d).erased ++ l.map g) := by
  intro l
  induction l with
  | nil =>
    intro d d' _ hrun
    obtain ⟨-, hv⟩ := h.pure_ok hrun
    refine ⟨fun _ hx => (nomatch hx), ?_⟩
    rw [hv, List.map_nil, List.append_nil, hid]
  | cons x l ih =>
    intro d d' hP hrun
    rw [forM_cons_eq] at hrun
    obtain ⟨_, d₁, hx, hrun⟩ := h.bind_ok hrun
    obtain ⟨hq, he⟩ := hf x d d₁ (hP x (List.mem_cons_self ..)) hx
    obtain ⟨hqs, hes⟩ := ih d₁ d' (fun y hy => hP y (List.mem_cons_of_mem _ hy)) hrun
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hq
      · have := hqs y hy
        rw [he] at this
        exact hmono y _ _ this
    · rw [hes, he, hget, hset, List.append_assoc]
      rfl

/-- A loop over at most one row whose write appends the row appends it. -/
private theorem forM_one {α β : Type} {f : α → m Unit} (get : Store → List β)
    (set : Store → List β → Store) (g : α → β) (Q : α → Prop)
    (hid : ∀ st, set st (get st) = st) {l : List α} {d d' : B.State}
    (hl : ∀ x ∈ l, l = [x] ∧ ∀ d₁, B.Runs (f x) d (.ok ()) d₁ →
      Q x ∧ (B.view d₁).erased = set (B.view d).erased (get (B.view d).erased ++ [g x]))
    (hrun : B.Runs (l.forM f) d (.ok ()) d') :
    (∀ x ∈ l, Q x) ∧
      (B.view d').erased = set (B.view d).erased (get (B.view d).erased ++ l.map g) := by
  cases l with
  | nil =>
    obtain ⟨-, hv⟩ := h.pure_ok hrun
    refine ⟨fun _ hx => (nomatch hx), ?_⟩
    rw [hv, List.map_nil, List.append_nil, hid]
  | cons x l =>
    obtain ⟨hl', hx⟩ := hl x (List.mem_cons_self ..)
    cases (List.cons.inj hl').2
    rw [forM_cons_eq] at hrun
    obtain ⟨_, d₁, hr, hrun⟩ := h.bind_ok hrun
    obtain ⟨-, hv⟩ := h.pure_ok hrun
    obtain ⟨hq, he⟩ := hx d₁ hr
    refine ⟨fun y hy => ?_, ?_⟩
    · cases List.mem_singleton.mp hy
      exact hq
    · rw [hv, he]
      rfl

private theorem writeComponents_ok {s : sql.Session} {e : Evaluation}
    (hekey : B.evaluationKey e.id = e.id) :
    ∀ (l : List Rat) (n : Nat) (d d' : B.State),
      (∀ e', (B.view d).evaluation e.id = some e' → e'.components.length = n) →
      B.Runs (((List.range' n l.length).zip l).forM fun x =>
        writeComponentWith (sql.ops s) e x.1 x.2) d (.ok ()) d' →
      (B.view d').erased = (B.view d).erased.mapEvaluation e.id fun e' =>
        { e' with components := e'.components ++ l } := by
  intro l
  induction l with
  | nil =>
    intro n d d' _ hrun
    obtain ⟨-, hv⟩ := h.pure_ok hrun
    rw [hv]
    simp only [List.append_nil]
    exact (mapEvaluation_id _ _).symm
  | cons w l ih =>
    intro n d d' hcount hrun
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, forM_cons_eq] at hrun
    obtain ⟨_, d₁, hx, hrun⟩ := h.bind_ok hrun
    unfold writeComponentWith at hx
    obtain ⟨params, d₀, hq, hx⟩ := h.bind_ok hx
    obtain ⟨hparams, hv₀⟩ := h.ofExcept_ok hq
    obtain ⟨c, d₂, hq, hx⟩ := h.bind_ok hx
    obtain ⟨-, hv⟩ := h.pure_ok hx
    obtain ⟨hpid, hw⟩ := ratOf_componentParams hparams
    have happ := h.insertEvaluationComponent s _ _ _ _ hq _ hw (by
      rw [hpid, show B.evaluationKey ⟨e.id.value⟩ = e.id from hekey, hv₀]
      intro e' he'
      rw [natOf32_componentParams hparams, hcount e' he'])
    rw [hpid, show B.evaluationKey ⟨e.id.value⟩ = e.id from hekey, hv₀, ← hv] at happ
    rw [ih (n + 1) d₁ d' (fun e' he' => by
        obtain ⟨e₀, he₀, heq⟩ := evaluation_of_mapEvaluation happ (fun _ => rfl) he'
        have hcomps : e'.components = e₀.components ++ [w] :=
          congrArg Evaluation.components heq
        rw [hcomps, List.length_append, hcount e₀ he₀]
        rfl) hrun, happ, mapEvaluation_comp]
    · congr 1
      funext e'
      simp [Function.comp, List.append_assoc]
    · exact fun _ => rfl

private theorem writeVerdicts_ok {s : sql.Session} {e : Evaluation}
    (hekey : B.evaluationKey e.id = e.id) :
    ∀ (l : List Verdict) (d d' : B.State), l.Pairwise (fun u v => u.name ≤ v.name) →
      (∀ e', (B.view d).evaluation e.id = some e' →
        ∀ u ∈ e'.verdicts, ∀ v ∈ l, u.name ≤ v.name) →
      B.Runs (l.forM (writeVerdictWith (sql.ops s) e)) d (.ok ()) d' →
      (B.view d').erased = (B.view d).erased.mapEvaluation e.id fun e' =>
        { e' with verdicts := e'.verdicts ++ l } := by
  intro l
  induction l with
  | nil =>
    intro d d' _ _ hrun
    obtain ⟨-, hv⟩ := h.pure_ok hrun
    rw [hv]
    simp only [List.append_nil]
    exact (mapEvaluation_id _ _).symm
  | cons x l ih =>
    intro d d' hsorted hbefore hrun
    rw [forM_cons_eq] at hrun
    obtain ⟨_, d₁, hx, hrun⟩ := h.bind_ok hrun
    unfold writeVerdictWith at hx
    obtain ⟨c, d₂, hq, hx⟩ := h.bind_ok hx
    obtain ⟨-, hv⟩ := h.pure_ok hx
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    have happ := h.insertVerdict s _ _ _ _ hq x (verdictOfRow_verdictParams e x) (by
      rw [show B.evaluationKey ⟨(verdictParams e x).evaluationId⟩ = e.id from hekey]
      exact fun e' he' u hu => hbefore e' he' u hu x (List.mem_cons_self ..))
    rw [show B.evaluationKey ⟨(verdictParams e x).evaluationId⟩ = e.id from hekey, ← hv] at happ
    rw [ih d₁ d' htail (fun e' he' u hu v hv' => by
        obtain ⟨e₀, he₀, heq⟩ := evaluation_of_mapEvaluation happ (fun _ => rfl) he'
        have hverdicts : e'.verdicts = e₀.verdicts ++ [x] := congrArg Evaluation.verdicts heq
        rw [hverdicts] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hbefore e₀ he₀ u hu v (List.mem_cons_of_mem _ hv')
        · cases List.mem_singleton.mp hu
          exact hhead v hv') hrun, happ, mapEvaluation_comp]
    · congr 1
      funext e'
      simp [Function.comp, List.append_assoc]
    · exact fun _ => rfl

private theorem writeEvaluationWith_ok {s : sql.Session} {id : StudyId} {e : Evaluation}
    {d d' : B.State} (hrun : B.Runs (writeEvaluationWith (sql.ops s) id e) d (.ok ()) d')
    (hkey : B.key id = id) (hekey : B.evaluationKey e.id = e.id)
    (hsorted : e.verdicts.Pairwise fun u v => u.name ≤ v.name)
    (hlast : (B.view d).erased.evaluation e.id = none →
      ∀ e' ∈ (B.view d).erased.evaluations id, e'.prefixLength < e.prefixLength) :
    (B.view d).erased.evaluation e.id = none ∧
      (B.view d').erased = { (B.view d).erased with
        evaluationRows := (B.view d).erased.evaluationRows ++ [(id, e.erased)] } := by
  unfold writeEvaluationWith at hrun
  obtain ⟨params, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨hparams, hv₁⟩ := h.ofExcept_ok hq
  obtain ⟨c, d₂, hq, hrun⟩ := h.bind_ok hrun
  split at hrun
  · exact (h.throw_ok hrun).elim
  · split at hrun
    · rename_i h1
      obtain ⟨_, d₃, hcomps, hverdicts⟩ := h.bind_ok hrun
      obtain ⟨hpid, hpsid, row, hrow, hdecode⟩ := evaluationOfRows_header_evaluationParams hparams
      obtain ⟨hfresh, happ⟩ := h.insertEvaluation s _ _ _ _ hq (eq_of_beq h1)
      rw [hpid, show B.evaluationKey ⟨e.id.value⟩ = e.id from hekey, hv₁] at hfresh
      have hfresh' : (B.view d).erased.evaluation e.id = none := by
        rw [evaluation_erased, hfresh]
        rfl
      have happ := happ row _ hrow hdecode (by
        rw [hpsid, show B.key ⟨id.value⟩ = id from hkey, hv₁]
        intro e' he'
        exact hlast hfresh' e'.erased (by
          rw [evaluations_erased]
          exact List.mem_map_of_mem he'))
      rw [hpid, hpsid, show B.evaluationKey ⟨e.id.value⟩ = e.id from hekey,
        show B.key ⟨id.value⟩ = id from hkey, hv₁] at happ
      have hnew : ∀ e', (B.view d₂).evaluation e.id = some e' → e'.erased = e.header :=
        fun e' he' => evaluation_of_append (x := e.header) hfresh happ he'
      rw [List.range_eq_range'] at hcomps
      have hc := h.writeComponents_ok hekey e.components 0 d₂ d₃ (fun e' he' =>
        congrArg (fun x : Evaluation => x.components.length) (hnew e' he')) hcomps
      have hv := h.writeVerdicts_ok hekey e.verdicts d₃ d' hsorted (fun e' he' u hu => by
        obtain ⟨e₀, he₀, heq⟩ := evaluation_of_mapEvaluation hc (fun _ => rfl) he'
        have h₁ := congrArg Evaluation.verdicts heq
        have h₂ := congrArg Evaluation.verdicts (hnew e₀ he₀)
        have hnil : e'.verdicts = [] := h₁.trans h₂
        rw [hnil] at hu
        cases hu) hverdicts
      refine ⟨hfresh', ?_⟩
      rw [hv, hc, happ, mapEvaluation_append_fresh hfresh', mapEvaluation_append_fresh hfresh']
      · simp [Evaluation.header, Evaluation.erased]
      · rfl
      · rfl
    · exact (h.throw_ok hrun).elim

private theorem writeTerminals_ok {s : sql.Session} {id : StudyId} {evalId : EvaluationId}
    (hkey : B.key id = id) (hekey : B.evaluationKey evalId = evalId) :
    ∀ (l : List (StudyId × EvaluationId)) (d d' : B.State),
      (∀ x ∈ l, x.1 = id ∧ x.2 = evalId) →
      B.Runs (l.forM fun x => writeTerminalWith (sql.ops s) x.1 x.2) d (.ok ()) d' →
      (B.view d').erased = l.foldl (fun st x => st.markTerminal x.1 x.2) (B.view d).erased := by
  intro l
  induction l with
  | nil =>
    intro d d' _ hrun
    obtain ⟨-, hv⟩ := h.pure_ok hrun
    rw [hv]
    rfl
  | cons x l ih =>
    intro d d' hl hrun
    rw [forM_cons_eq] at hrun
    obtain ⟨_, d₁, hx, hrun⟩ := h.bind_ok hrun
    obtain ⟨hx₁, hx₂⟩ := hl x (List.mem_cons_self ..)
    rw [ih d₁ d' (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hrun,
      h.writeTerminalWith_ok hx (hx₁ ▸ hkey) (hx₂ ▸ hekey)]
    rfl

private theorem write_ok {s : sql.Session} {a : Appended} {id : StudyId} {evalId : EvaluationId}
    {d d' : B.State} (hrun : B.Runs (writeWith (sql.ops s) a) d (.ok ()) d')
    (hunder : a.Under id evalId) (hordered : a.Ordered (B.view d)) (hkey : B.key id = id)
    (hekey : B.evaluationKey evalId = evalId) :
    (∀ x ∈ a.studies, (B.view d).study x.id = none) ∧
      (∀ x ∈ a.evaluations, (B.view d).evaluation x.2.id = none) ∧
      (B.view d').erased = (a.apply (B.view d)).erased := by
  obtain ⟨hstudies, hcharges, henrollments, hscores, hadmissions, hexclusions, hevaluations,
    hterminal⟩ := hunder
  obtain ⟨hen, had, hev⟩ := hordered
  unfold writeWith at hrun
  obtain ⟨_, d₁, h₁, hrun⟩ := h.bind_ok hrun
  obtain ⟨_, d₂, h₂, hrun⟩ := h.bind_ok hrun
  obtain ⟨_, d₃, h₃, hrun⟩ := h.bind_ok hrun
  obtain ⟨_, d₄, h₄, hrun⟩ := h.bind_ok hrun
  obtain ⟨_, d₅, h₅, hrun⟩ := h.bind_ok hrun
  obtain ⟨_, d₆, h₆, hrun⟩ := h.bind_ok hrun
  obtain ⟨_, d₇, h₇, hrun⟩ := h.bind_ok hrun
  obtain ⟨hf₁, e₁⟩ := h.forM_append Store.studies (fun st l => { st with studies := l })
    (fun x => x)
    (fun x => x.id = id ∧ x.status = .active ∧ x.terminalEvaluation = none ∧ x.specification.Valid)
    (fun x st => st.study x.id = none) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl)
    (fun x st l hx => by
      unfold Store.study at hx ⊢
      rw [List.find?_append, Option.or_eq_none_iff] at hx
      exact hx.1)
    (fun x d d' hP hr => h.writeStudyWith_ok hr (hP.1 ▸ hkey) hP.2.1 hP.2.2.1 hP.2.2.2)
    a.studies d d₁ hstudies h₁
  obtain ⟨-, e₂⟩ := h.forM_append Store.errorBudgetCharges
    (fun st l => { st with errorBudgetCharges := l }) (fun x => x) (fun x => x.study = id)
    (fun _ _ => True)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => trivial)
    (fun x d d' hP hr => ⟨trivial, h.writeChargeWith_ok hr (hP ▸ hkey)⟩) a.charges d₁ d₂ hcharges h₂
  have hrows₂ : (B.view d₂).enrollmentRows = (B.view d).enrollmentRows := by
    have r₁ := congrArg Store.enrollmentRows e₁
    have r₂ := congrArg Store.enrollmentRows e₂
    exact r₂.trans r₁
  obtain ⟨-, e₃⟩ := h.forM_one Store.enrollmentRows
    (fun st l => { st with enrollmentRows := l }) (fun x => x) (fun _ => True) (fun _ => rfl)
    (fun x hx => ⟨(hen x hx).1, fun d₁ hr => ⟨trivial,
      h.writeEnrollmentWith_ok hr (henrollments x hx ▸ hkey) (by
        unfold Store.enrollments
        rw [hrows₂, henrollments x hx]
        exact henrollments x hx ▸ (hen x hx).2)⟩⟩) h₃
  obtain ⟨-, e₄⟩ := h.forM_append Store.scoreRows
    (fun st l => { st with scoreRows := l }) (fun x => x) (fun x => x.1 = id) (fun _ _ => True)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => trivial)
    (fun x d d' hP hr => ⟨trivial, h.writeScoreWith_ok hr (hP ▸ hkey)⟩) a.scores d₃ d₄ hscores h₄
  have hrows₄ : (B.view d₄).admissionRows = (B.view d).admissionRows := by
    have r₁ := congrArg Store.admissionRows e₁
    have r₂ := congrArg Store.admissionRows e₂
    have r₃ := congrArg Store.admissionRows e₃
    have r₄ := congrArg Store.admissionRows e₄
    exact r₄.trans (r₃.trans (r₂.trans r₁))
  obtain ⟨-, e₅⟩ := h.forM_one Store.admissionRows
    (fun st l => { st with admissionRows := l }) (fun x => x) (fun _ => True) (fun _ => rfl)
    (fun x hx => ⟨(had x hx).1, fun d₁ hr => ⟨trivial,
      h.writeAdmissionWith_ok hr (hadmissions x hx ▸ hkey) (by
        unfold Store.admissions
        rw [hrows₄, hadmissions x hx]
        exact hadmissions x hx ▸ (had x hx).2)⟩⟩) h₅
  obtain ⟨-, e₆⟩ := h.forM_append Store.exclusionRows
    (fun st l => { st with exclusionRows := l }) (fun x => x) (fun x => x.1 = id) (fun _ _ => True)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => trivial)
    (fun x d d' hP hr => ⟨trivial, h.writeExclusionWith_ok hr (hP ▸ hkey)⟩)
    a.exclusions d₅ d₆ hexclusions h₆
  have hrows : (B.view d₆).erased.evaluationRows = (B.view d).erased.evaluationRows := by
    rw [e₆, e₅, e₄, e₃, e₂, e₁]
  obtain ⟨hf₇, e₇⟩ := h.forM_one Store.evaluationRows
    (fun st l => { st with evaluationRows := l })
    (fun x : StudyId × Evaluation => (x.1, x.2.erased))
    (fun x => (B.view d₆).erased.evaluation x.2.id = none) (fun _ => rfl)
    (fun x hx => ⟨(hev x hx).1, fun d₁ hr =>
      h.writeEvaluationWith_ok hr ((hevaluations x hx).1 ▸ hkey) ((hevaluations x hx).2 ▸ hekey)
        (hev x hx).2.1 (by
          intro hnone e' he'
          unfold Store.evaluation at hnone
          unfold Store.evaluations at he'
          rw [hrows] at hnone he'
          rw [(hevaluations x hx).1] at he'
          exact prefix_erased ((hevaluations x hx).1 ▸ (hev x hx).2.2) hnone e' he')⟩) h₇
  have e₈ := h.writeTerminals_ok hkey hekey a.terminal d₇ d' hterminal hrun
  refine ⟨hf₁, ?_, ?_⟩
  · intro x hx
    have := hf₇ x hx
    unfold Store.evaluation at this
    rw [hrows] at this
    have hnone : (B.view d).erased.evaluation x.2.id = none := this
    rw [evaluation_erased, Option.map_eq_none_iff] at hnone
    exact hnone
  · rw [Appended.apply, erased_foldl_markTerminal, e₈]
    congr 1
    rw [e₇, e₆, e₅, e₄, e₃, e₂, e₁]
    simp only [erased, List.map_append, List.map_id']

/-- A write of the rows a transition from `p` to `p'` appended that returns
commits them, when they are rows of one study under identities the backend
stores as written, they arrive in the order of their keys
(`Appended.Ordered`), and the store with them, the evaluations among them new
to it, is one a load rebuilds. -/
theorem writeWith_sound {s : sql.Session} {p p' : Store} {id : StudyId} {evalId : EvaluationId}
    {d d' : B.State} (hrun : B.Runs (writeWith (sql.ops s) (appended p p')) d (.ok ()) d')
    (hunder : (appended p p').Under id evalId) (hordered : (appended p p').Ordered (B.view d))
    (hkey : B.key id = id) (hekey : B.evaluationKey evalId = evalId)
    (hreb : (∀ x ∈ (appended p p').evaluations, (B.view d).evaluation x.2.id = none) →
      ((appended p p').apply (B.view d)).Rebuilt) :
    (B.view d).Commits p p' (B.view d') := by
  obtain ⟨hs, he, herased⟩ := h.write_ok hrun hunder hordered hkey hekey
  exact ⟨hs, he, Rebuilt.eq_of_erased (h.rebuilt d') (hreb he) herased⟩

end Writes

/-! ### Transactions -/

section Transactions

variable {Outcome : Type} {host : Host Outcome}

/-- Every run of `x` from a store with the invariant rolls back, or commits
a transition `t` of a load of the store and returns only what it
committed. -/
private def TransactsOn (B : Storage m Error) {α : Type} (x : m α)
    (t : Store → α → Store → Store → Prop) : Prop :=
  ∀ d r d', (B.view d).Invariant → B.Runs x d r d' →
    (B.view d' = B.view d ∧ ∀ a, r ≠ .ok a) ∨
      ∃ a p p', t (B.view d) a p p' ∧ Store.Commits (B.view d) p p' (B.view d') ∧
        ∀ b, r = .ok b → b = a

omit [Monad m] [MonadExcept Error m] [TicketSource m] in
private theorem TransactsOn.refines {α : Type} {x : m α}
    {t : Store → α → Store → Store → Prop} {u : α → Store → Store → Prop}
    (hx : TransactsOn B x t) (hu : ∀ a st st', u a st st' → Step host st st')
    (ht : ∀ st a p p' st', st.Invariant → t st a p p' → Store.Commits st p p' st' → u a st st') :
    B.Refines host x u := by
  intro d r d' hd hrun
  rcases hx d r d' hd hrun with ⟨hst, hr⟩ | ⟨a, p, p', hload, hc, hr⟩
  · cases r with
    | ok b => exact absurd rfl (hr b)
    | error e => exact Or.inl hst
  · have ha := ht _ a p p' _ hd hload hc
    cases r with
    | ok b => exact hr b rfl ▸ ha
    | error e => exact Or.inr (hu a _ _ ha)

variable (h : SqlContract B sql)
include h

private theorem identityWith_run {d d' : B.State} {r : Except Error String}
    (hrun : B.Runs (identityWith : m String) d r d') :
    B.view d' = B.view d ∧ ∀ x, r = .ok x → ∃ a b c, x = uuidOfTickets a b c := by
  unfold identityWith at hrun
  rcases h.runBind _ _ d r d' hrun with ⟨a, d₁, ha, hrun⟩ | ⟨e, he, rfl⟩
  · have hv₁ := h.runDraw _ _ _ ha
    rcases h.runBind _ _ d₁ r d' hrun with ⟨b, d₂, hb, hrun⟩ | ⟨e, he, rfl⟩
    · have hv₂ := h.runDraw _ _ _ hb
      rcases h.runBind _ _ d₂ r d' hrun with ⟨c, d₃, hc, hrun⟩ | ⟨e, he, rfl⟩
      · have hv₃ := h.runDraw _ _ _ hc
        obtain ⟨rfl, hv⟩ := h.runPure _ _ _ _ hrun
        exact ⟨hv.trans (hv₃.trans (hv₂.trans hv₁)), fun x hx =>
          ⟨a, b, c, (Except.ok.inj hx).symm⟩⟩
      · exact ⟨(h.runDraw _ _ _ he).trans (hv₂.trans hv₁), (fun _ hx => nomatch hx)⟩
    · exact ⟨(h.runDraw _ _ _ he).trans hv₁, (fun _ hx => nomatch hx)⟩
  · exact ⟨h.runDraw _ _ _ he, (fun _ hx => nomatch hx)⟩

/-- A program that leaves the store as it is, followed by a transaction on
what it returns, is that transaction. -/
private theorem transacts_bind {α β : Type} {x : m α} {f : α → m β} {P : α → Prop}
    {t : Store → β → Store → Store → Prop}
    (hx : ∀ d r d', B.Runs x d r d' → B.view d' = B.view d ∧ ∀ a, r = .ok a → P a)
    (hf : ∀ a, P a → TransactsOn B (f a) t) : TransactsOn B (x >>= f) t := by
  intro d r d' hd hrun
  rcases h.runBind x f d r d' hrun with ⟨a, d₁, ha, hrun⟩ | ⟨e, he, rfl⟩
  · obtain ⟨hv, hP⟩ := hx _ _ _ ha
    have key := hf a (hP a rfl) d₁ r d' (hv ▸ hd) hrun
    rw [hv] at key
    exact key
  · exact Or.inl ⟨(hx _ _ _ he).1, (fun a ha => nomatch ha)⟩

private theorem loadLockedWith_ok {s : sql.Session} {id : StudyId} {readOnly : Bool}
    {d d' : B.State} {x : StudyId × Store}
    (hrun : B.Runs (loadLockedWith (sql.ops s) id readOnly) d (.ok x) d') :
    B.view d' = B.view d ∧
      ∃ st, st.id = B.key id ∧ x.1 = st.id ∧ (B.view d).LoadsStudy st x.2 := by
  unfold loadLockedWith at hrun
  obtain ⟨_, d₁, hlock, hrun⟩ := h.bind_ok hrun
  have hv₁ : B.view d₁ = B.view d := by
    unfold lockStudyWith at hlock
    split at hlock
    · exact (h.pure_ok hlock).2
    · obtain ⟨row, d₀, hq, hlock⟩ := h.bind_ok hlock
      obtain ⟨hv, -⟩ := h.lockStudy s _ _ _ _ hq
      split at hlock
      · exact (h.pure_ok hlock).2.trans hv
      · exact (h.throw_ok hlock).elim
  obtain ⟨p, d₂, hload, hrun⟩ := h.bind_ok hrun
  obtain ⟨hv₂, st, hst, hloads⟩ := h.loadWith_sound hload
  rw [hv₁] at hloads
  obtain ⟨hs, scores, exclusions, hsc, hex, rfl⟩ := hloads
  have hrun : B.Runs (pure (st.id, studyRows (B.view d) st scores exclusions) : m (StudyId × Store))
      d₂ (.ok x) d' := hrun
  obtain ⟨rfl, hv₃⟩ := h.pure_ok hrun
  exact ⟨hv₃.trans (hv₂.trans hv₁), st, hst, rfl, hs, scores, exclusions, hsc, hex, rfl⟩

/-- A transaction of a transition that returns ran the transition on a load
of the study. -/
private theorem studyOpWith_result {α : Type} {id : StudyId}
    {f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store)} {d d' : B.State} {a : α}
    (hrun : B.Runs (studyOpWith sql host id f) d (.ok a) d') :
    ∃ sid p p', f host sid p = .ok (a, p') := by
  unfold studyOpWith at hrun
  rcases h.commit _ d _ d' hrun with ⟨-, hr⟩ | ⟨s, b, hbody, hr⟩
  · exact absurd rfl (hr a)
  · cases hr a rfl
    obtain ⟨loaded, d₁, -, hbody⟩ := h.bind_ok hbody
    obtain ⟨result, d₂, hres, hbody⟩ := h.bind_ok hbody
    obtain ⟨hres, -⟩ := h.ofExcept_ok hres
    obtain ⟨_, d₃, -, hbody⟩ := h.bind_ok hbody
    obtain ⟨rfl, -⟩ := h.pure_ok hbody
    exact ⟨loaded.1, loaded.2, result.2, mapError_ok hres⟩

/-- A run of a transition on a session that returns, from a store with the
invariant, ran the transition on a load of the study and wrote what it
appended: the rows plain rows of the study, in the order of their keys. -/
private theorem studyOpIn_ok {α : Type} {s : sql.Session} {id : StudyId}
    {f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store)}
    (hf : ∀ sid p a p', f host sid p = .ok (a, p') → (appended p p').Plain sid)
    (hordered : ∀ st s p a p', st.Invariant → st.LoadsStudy s p → f host s.id p = .ok (a, p') →
      (appended p p').Ordered st)
    {d d' : B.State} {a : α} (hd : (B.view d).Invariant)
    (hbody : B.Runs (studyOpIn (sql.ops s) host id f) d (.ok a) d') :
    ∃ p p', (∃ st, st.id = B.key id ∧ (B.view d).LoadsStudy st p ∧ f host st.id p = .ok (a, p')) ∧
      (B.view d).Commits p p' (B.view d') := by
  obtain ⟨loaded, d₁, hload, hbody⟩ := h.bind_ok hbody
  obtain ⟨hv₁, st, hst, hfst, hloads⟩ := h.loadLockedWith_ok hload
  obtain ⟨result, d₂, hres, hbody⟩ := h.bind_ok hbody
  obtain ⟨hres, hv₂⟩ := h.ofExcept_ok hres
  obtain ⟨_, d₃, hwrite, hbody⟩ := h.bind_ok hbody
  obtain ⟨rfl, hv₃⟩ := h.pure_ok hbody
  replace hres : f host st.id loaded.2 = .ok (result.1, result.2) := by
    rw [← hfst]
    exact mapError_ok hres
  obtain ⟨hunder, hev, hterm⟩ := hf _ _ _ _ hres
  have hkey : B.key st.id = st.id := h.keyFixed d st (Store.study_eq_some hloads.1).1
  have hcommit := h.writeWith_sound hwrite (hunder ⟨st.id.value⟩)
    ((hv₂.trans hv₁) ▸ hordered _ _ _ _ _ hd hloads hres) hkey
    (Storage.evaluationKey_eq hkey)
    (fun _ => Rebuilt.apply_plain (h.rebuilt d₂) hev hterm fun x hx =>
      ((hunder ⟨st.id.value⟩).1 x hx).2.2.1)
  rw [hv₂.trans hv₁, ← hv₃] at hcommit
  exact ⟨loaded.2, result.2, ⟨st, hst, hloads, hres⟩, hcommit⟩

/-- A transaction of a transition that appends plain rows of the study, in
the order of their keys on a load of a store with the invariant, commits the
transition on a load of the study. -/
private theorem studyOpWith_transacts {α : Type} (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store))
    (hf : ∀ sid p a p', f host sid p = .ok (a, p') → (appended p p').Plain sid)
    (hordered : ∀ st s p a p', st.Invariant → st.LoadsStudy s p → f host s.id p = .ok (a, p') →
      (appended p p').Ordered st) :
    TransactsOn B (studyOpWith sql host id f) fun st a p p' =>
      ∃ s, s.id = B.key id ∧ st.LoadsStudy s p ∧ f host s.id p = .ok (a, p') := by
  intro d r d' hd hrun
  unfold studyOpWith at hrun
  rcases h.commit _ d r d' hrun with hroll | ⟨s, a, hbody, hr⟩
  · exact Or.inl hroll
  · obtain ⟨p, p', ht, hc⟩ := h.studyOpIn_ok hf hordered hd hbody
    exact Or.inr ⟨a, p, p', ht, hc, hr⟩

/-- A registration on a session under a drawn identity that returns ran on a
load of the account and wrote what it appended. -/
private theorem registerIn_ok {s : sql.Session} {spec : StudySpec} {ta tb tc : Ticket}
    {d d' : B.State} {a : StudyId}
    (hbody : B.Runs (registerIn (sql.ops s) host ⟨uuidOfTickets ta tb tc⟩ spec) d (.ok a) d') :
    a = ⟨uuidOfTickets ta tb tc⟩ ∧ ∃ p p',
      ((B.view d).LoadsAccount spec.budgetAccount p ∧ p.register host a spec = .ok p') ∧
        (B.view d).Commits p p' (B.view d') := by
  have hkey := h.keyDrawn ta tb tc
  obtain ⟨st, d₁, hload, hbody⟩ := h.bind_ok hbody
  obtain ⟨hv₁, hst⟩ := h.loadRegistrationWith_sound hload
  split at hbody
  · exact (h.throw_ok hbody).elim
  · rename_i st' hreg
    obtain ⟨_, d₂, hwrite, hbody⟩ := h.bind_ok hbody
    obtain ⟨rfl, hv₂⟩ := h.pure_ok hbody
    obtain ⟨hfresh, ⟨hunder, hev, hterm⟩, hordered⟩ := register_under hreg
    rcases hst with ⟨-, hacct⟩ | ⟨x, hx, rfl⟩
    · have hcommit := h.writeWith_sound hwrite (hunder ⟨uuidOfTickets ta tb tc⟩)
        (hordered _) hkey
        (Storage.evaluationKey_eq hkey)
        (fun _ => Rebuilt.apply_plain (h.rebuilt d₁) hev hterm fun x hx =>
          ((hunder ⟨uuidOfTickets ta tb tc⟩).1 x hx).2.2.1)
      rw [hv₁, ← hv₂] at hcommit
      exact ⟨rfl, st, st', ⟨hacct, hreg⟩, hcommit⟩
    · have hid : x.id = ⟨uuidOfTickets ta tb tc⟩ := (Store.study_eq_some hx).2.trans hkey
      have hsome : Store.study { Store.initial [] with studies := [x] }
          ⟨uuidOfTickets ta tb tc⟩ = some x := by
        simp [Store.study, hid]
      rw [hsome] at hfresh
      cases hfresh

private theorem registerWith_transacts (spec : StudySpec) :
    TransactsOn B (registerWith sql host spec) fun st id p p' =>
      st.LoadsAccount spec.budgetAccount p ∧ p.register host id spec = .ok p' := by
  unfold registerWith
  refine h.transacts_bind (P := fun x => ∃ a b c, x = uuidOfTickets a b c)
    (fun d r d' hrun => h.identityWith_run hrun) fun id hid => ?_
  obtain ⟨ta, tb, tc, rfl⟩ := hid
  intro d r d' _ hrun
  rcases h.commit _ d r d' hrun with hroll | ⟨s, a, hbody, hr⟩
  · exact Or.inl hroll
  · obtain ⟨-, p, p', ht, hc⟩ := h.registerIn_ok hbody
    exact Or.inr ⟨a, p, p', ht, hc, hr⟩

private theorem enrollWith_transacts (id : StudyId) (unit : UnitId) (data : EnrollmentData) :
    TransactsOn B (enrollWith sql host id unit data) fun st e p p' =>
      ∃ s ticket, s.id = B.key id ∧ st.LoadsStudy s p ∧
        p.enroll host s.id unit data ticket = .ok (e, p') := by
  unfold enrollWith
  refine h.transacts_bind (P := fun _ => True)
    (fun d r d' hrun => ⟨h.runDraw d r d' hrun, fun _ _ => trivial⟩) fun ticket _ => ?_
  intro d r d' hd hrun
  rcases h.studyOpWith_transacts id _ (fun _ _ _ _ hf => enroll_under hf)
    (fun _ _ _ _ _ hst hp hf => enroll_ordered hst hp hf) d r d' hd hrun with
    hroll | ⟨a, p, p', ⟨s, hs, hp, hf⟩, hc, hr⟩
  · exact Or.inl hroll
  · exact Or.inr ⟨a, p, p', ⟨s, ticket, hs, hp, hf⟩, hc, hr⟩

omit [Monad m] [MonadExcept Error m] [TicketSource m] h in
private theorem score_map {unit : UnitId} {arm : Option Arm} {value : Rat} {sid : StudyId}
    {p : Store} {a : Unit} {p' : Store}
    (hf : ((p.score host sid unit arm value).map fun st' => ((), st')) = .ok (a, p')) :
    p.score host sid unit arm value = .ok p' := by
  cases hsc : p.score host sid unit arm value with
  | error e => rw [hsc] at hf; cases hf
  | ok q => rw [hsc] at hf; cases hf; rfl

private theorem scoreWith_transacts (id : StudyId) (unit : UnitId) (arm : Option Arm)
    (value : Rat) :
    TransactsOn B (scoreWith sql host id unit arm value) fun st _ p p' =>
      ∃ s, s.id = B.key id ∧ st.LoadsStudy s p ∧ p.score host s.id unit arm value = .ok p' := by
  intro d r d' hd hrun
  unfold scoreWith at hrun
  rcases h.studyOpWith_transacts id _ (fun _ _ _ _ hf => (score_under (score_map hf)).1)
    (fun st _ _ _ _ _ _ hf => (score_under (score_map hf)).2 st) d r d' hd hrun with
    hroll | ⟨a, p, p', ⟨s, hs, hp, hf⟩, hc, hr⟩
  · exact Or.inl hroll
  · exact Or.inr ⟨a, p, p', ⟨s, hs, hp, score_map hf⟩, hc, hr⟩

private theorem admitWith_transacts (id : StudyId) (unit : UnitId) :
    TransactsOn B (admitWith sql host id unit) fun st x p p' =>
      ∃ s, s.id = B.key id ∧ st.LoadsStudy s p ∧ p.admit host s.id unit = .ok (x, p') :=
  h.studyOpWith_transacts id _ (fun _ _ _ _ hf => admit_under hf)
    fun _ _ _ _ _ hst hp hf => admit_ordered hst hp hf

/-- An evaluation on a session under a drawn identity that returns, from a
store with the invariant, ran on a load of the study and wrote what it
appended. -/
private theorem evaluateIn_ok {s : sql.Session} {id : StudyId} {verdicts : List Verdict}
    {ta tb tc : Ticket} {d d' : B.State} {a : Evaluation} (hd : (B.view d).Invariant)
    (hbody : B.Runs (evaluateIn (sql.ops s) host id verdicts ⟨uuidOfTickets ta tb tc⟩)
      d (.ok a) d') :
    ∃ p p', (∃ st evalId, st.id = B.key id ∧ (B.view d).LoadsStudy st p ∧
        p.evaluate host st.id (sortVerdicts verdicts) evalId = .ok (a, p')) ∧
      (B.view d).Commits p p' (B.view d') := by
  have hekey : B.evaluationKey ⟨uuidOfTickets ta tb tc⟩ = ⟨uuidOfTickets ta tb tc⟩ :=
    Storage.evaluationKey_eq (h.keyDrawn ta tb tc)
  obtain ⟨loaded, d₁, hload, hbody⟩ := h.bind_ok hbody
  obtain ⟨hv₁, st, hst, hfst, hloads⟩ := h.loadLockedWith_ok hload
  split at hbody
  · obtain ⟨_, d₂, -, hbody⟩ := h.bind_ok hbody
    exact (h.throw_ok hbody).elim
  · exact (h.throw_ok hbody).elim
  · rename_i e st' hev
    obtain ⟨_, d₂, hwrite, hbody⟩ := h.bind_ok hbody
    obtain ⟨rfl, hv₂⟩ := h.pure_ok hbody
    rw [hfst] at hev
    have hkey : B.key st.id = st.id := h.keyFixed d st (Store.study_eq_some hloads.1).1
    obtain ⟨hs, scores, exclusions, hsc, hex, hp⟩ := hloads
    have hev' := hev
    rw [hp] at hev'
    obtain ⟨hid, hverdicts, ⟨n, ev, hdec⟩, happ⟩ := evaluate_appended_eq hev'
    rw [← hp] at happ
    have hunder : (appended loaded.2 st').Under st.id ⟨uuidOfTickets ta tb tc⟩ := by
      rw [happ]
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp [hid], ?_⟩
      intro x hx
      dsimp only at hx
      split at hx
      · cases List.mem_singleton.mp hx
        exact ⟨rfl, rfl⟩
      · cases hx
    have hordered : (appended loaded.2 st').Ordered (B.view d₁) :=
      hv₁ ▸ evaluate_ordered hd ⟨hs, scores, exclusions, hsc, hex, hp⟩
        (sortVerdicts_pairwise verdicts) hev
    have hcommit := h.writeWith_sound hwrite hunder hordered hkey hekey (fun hfresh => by
      rw [happ, hv₁] at hfresh ⊢
      have hreb := Rebuilt.apply_evaluation (h.rebuilt d) hd.settled hs
        (hfresh (st.id, a) (List.mem_singleton_self _)) (n := n) (ev := ev)
        (by rw [hverdicts]; exact hdec)
      rw [hid] at hreb
      exact hreb)
    rw [hv₁, ← hv₂] at hcommit
    exact ⟨loaded.2, st', ⟨st, _, hst, ⟨hs, scores, exclusions, hsc, hex, hp⟩, hev⟩, hcommit⟩

private theorem evaluateWith_transacts (id : StudyId) (verdicts : List Verdict) :
    TransactsOn B (evaluateWith sql host id verdicts) fun st e p p' =>
      ∃ s evalId, s.id = B.key id ∧ st.LoadsStudy s p ∧
        p.evaluate host s.id (sortVerdicts verdicts) evalId = .ok (e, p') := by
  unfold evaluateWith
  refine h.transacts_bind (P := fun x => ∃ a b c, x = uuidOfTickets a b c)
    (fun d r d' hrun => h.identityWith_run hrun) fun evalId hid => ?_
  obtain ⟨ta, tb, tc, rfl⟩ := hid
  intro d r d' hd hrun
  rcases h.commit _ d r d' hrun with hroll | ⟨s, a, hbody, hr⟩
  · exact Or.inl hroll
  · obtain ⟨p, p', ht, hc⟩ := h.evaluateIn_ok hd hbody
    exact Or.inr ⟨a, p, p', ht, hc, hr⟩

private theorem resumeWith_reads (id : StudyId) : B.Reads (resumeWith sql host id) := by
  intro d r d' hrun
  unfold resumeWith at hrun
  rcases h.runBind _ _ d r d' hrun with ⟨x, d₁, hx, hrun⟩ | ⟨e, he, -⟩
  · exact (h.snapshot _ d₁ r d' hrun).1.trans (h.identityWith_run hx).1
  · exact (h.identityWith_run he).1

private theorem readWith_reads (id : StudyId) : B.Reads (readWith sql host id) := by
  intro d r d' hrun
  unfold readWith studyReadWith at hrun
  exact (h.snapshot _ d r d' hrun).1

private theorem checkEvaluationIdWith_ok {s : sql.Session} {id : EvaluationId} {d d' : B.State}
    (hrun : B.Runs (checkEvaluationIdWith (sql.ops s) id) d (.ok ()) d') :
    B.view d' = B.view d ∧ (B.view d).evaluation (B.evaluationKey id) = none := by
  unfold checkEvaluationIdWith at hrun
  obtain ⟨row, d₁, hq, hrun⟩ := h.bind_ok hrun
  obtain ⟨hv, hrow⟩ := h.selectEvaluationId s _ _ _ _ hq
  cases row with
  | none => exact ⟨(h.pure_ok hrun).2.trans hv, hrow rfl⟩
  | some r => exact (h.throw_ok hrun).elim

private theorem resumeLoadedWith_ok {s : sql.Session} {id : StudyId} {evalId : EvaluationId}
    {st : Store} {d d' : B.State} {e : Evaluation}
    (hrun : B.Runs (resumeLoadedWith (sql.ops s) host id evalId st) d (.ok e) d') :
    B.view d' = B.view d ∧ st.resume host id evalId = .ok e ∧
      ((st.evaluation e.id).isNone → (B.view d).evaluation (B.evaluationKey e.id) = none) := by
  unfold resumeLoadedWith at hrun
  obtain ⟨e', d₁, hres, hrun⟩ := h.bind_ok hrun
  obtain ⟨hres, hv⟩ := h.ofExcept_ok hres
  split at hrun
  · obtain ⟨_, d₂, hcheck, hrun⟩ := h.bind_ok hrun
    obtain ⟨rfl, hv₂⟩ := h.pure_ok hrun
    obtain ⟨hv₁, hfresh⟩ := h.checkEvaluationIdWith_ok hcheck
    refine ⟨hv₂.trans (hv₁.trans hv), mapError_ok hres, fun _ => ?_⟩
    rw [← hv]
    exact hfresh
  · rename_i hsome
    obtain ⟨rfl, hv₂⟩ := h.pure_ok hrun
    exact ⟨hv₂.trans hv, mapError_ok hres, fun hnone => absurd hnone hsome⟩

/-- A resumption on a session under a drawn identity that returns leaves the
store as it is, ran on a load of the study and checked a rebuilt
evaluation's identity across the store. -/
private theorem resumeIn_ok {s : sql.Session} {id : StudyId} {ta tb tc : Ticket}
    {d d' : B.State} {e : Evaluation}
    (hbody : B.Runs (resumeIn (sql.ops s) host id ⟨uuidOfTickets ta tb tc⟩) d (.ok e) d') :
    B.view d' = B.view d ∧ ∃ st p evalId, st.id = B.key id ∧ (B.view d).LoadsStudy st p ∧
      p.resume host st.id evalId = .ok e ∧
      ((p.evaluation e.id).isNone → (B.view d).evaluation e.id = none) := by
  obtain ⟨loaded, d₃, hload, hbody⟩ := h.bind_ok hbody
  obtain ⟨hv₃, st, hst, hfst, hloads⟩ := h.loadLockedWith_ok hload
  obtain ⟨hv, hres, hcheck⟩ := h.resumeLoadedWith_ok hbody
  rw [hfst] at hres
  refine ⟨hv.trans hv₃, st, loaded.2, ⟨uuidOfTickets ta tb tc⟩, hst, hloads, hres,
    fun hnone => ?_⟩
  have hfresh := hcheck hnone
  rw [hv₃] at hfresh
  obtain ⟨-, scores, exclusions, -, -, hp⟩ := hloads
  have hstudy : loaded.2.study st.id = some st := by
    rw [hp]
    simp [studyRows, Store.study]
  rcases Store.resume_identity hstudy hres with ⟨hlatest, -, -⟩ | ⟨hid, -⟩
  · have hmem := (mem_rowsOf _ _ _).mp (Store.latestEvaluation_mem hlatest)
    exact absurd rfl
      (Store.evaluation_eq_none.mp (Option.isNone_iff_eq_none.mp hnone) st.id e hmem)
  · rw [hid, Storage.evaluationKey_eq (h.keyDrawn ta tb tc)] at hfresh
    rw [hid]
    exact hfresh

private theorem resumeWith_result {id : StudyId} {d d' : B.State} {e : Evaluation}
    (hrun : B.Runs (resumeWith sql host id) d (.ok e) d') :
    ∃ s p evalId, s.id = B.key id ∧ (B.view d).LoadsStudy s p ∧
      p.resume host s.id evalId = .ok e ∧
      ((p.evaluation e.id).isNone → (B.view d).evaluation e.id = none) := by
  unfold resumeWith at hrun
  obtain ⟨x, d₁, hx, hrun⟩ := h.bind_ok hrun
  obtain ⟨hv₁, hid⟩ := h.identityWith_run hx
  obtain ⟨ta, tb, tc, rfl⟩ := hid x rfl
  obtain ⟨s, d₂, hbody⟩ := (h.snapshot _ d₁ _ d' hrun).2 e rfl
  have key := (h.resumeIn_ok hbody).2
  rw [hv₁] at key
  exact key

/-- A read on a session that returns leaves the store as it is and ran on a
load of the study. -/
private theorem studyReadIn_ok {α : Type} {s : sql.Session} {id : StudyId}
    {f : Host Outcome → StudyId → Store → Except Savi.Error α} {d d' : B.State} {a : α}
    (hbody : B.Runs (studyReadIn (sql.ops s) host id f) d (.ok a) d') :
    B.view d' = B.view d ∧
      ∃ st p, st.id = B.key id ∧ (B.view d).LoadsStudy st p ∧ f host st.id p = .ok a := by
  obtain ⟨loaded, d₂, hload, hbody⟩ := h.bind_ok hbody
  obtain ⟨hv₁, st, hst, hfst, hloads⟩ := h.loadLockedWith_ok hload
  obtain ⟨hres, hv₂⟩ := h.ofExcept_ok hbody
  refine ⟨hv₂.trans hv₁, st, loaded.2, hst, hloads, ?_⟩
  rw [← hfst]
  exact mapError_ok hres

private theorem readWith_result {id : StudyId} {d d' : B.State} {v : StudyView}
    (hrun : B.Runs (readWith sql host id) d (.ok v) d') :
    ∃ s p, s.id = B.key id ∧ (B.view d).LoadsStudy s p ∧ p.read s.id = .ok v := by
  unfold readWith studyReadWith at hrun
  obtain ⟨s, d₁, hbody⟩ := (h.snapshot _ d _ d' hrun).2 v rfl
  exact (h.studyReadIn_ok hbody).2

/-- An enrollment that returns carries the ticket its run drew: the run is
the draw of that ticket and then the transaction that enrolls with it. -/
theorem enroll_ticket {id : StudyId} {unit : UnitId} {data : EnrollmentData} {d d' : B.State}
    {e : Enrollment} (hrun : B.Runs (enrollWith sql host id unit data) d (.ok e) d') :
    ∃ d₁, B.Runs (TicketSource.draw : m Ticket) d (.ok e.ticket) d₁ ∧
      B.Runs (studyOpWith sql host id fun host id st => st.enroll host id unit data e.ticket)
        d₁ (.ok e) d' := by
  unfold enrollWith at hrun
  obtain ⟨ticket, d₁, hdraw, hop⟩ := h.bind_ok hrun
  obtain ⟨sid, p, p', hf⟩ := h.studyOpWith_result hop
  cases Store.enroll_ticket hf
  exact ⟨d₁, hdraw, hop⟩

/-- Under the contract the runtime over the backend meets the contract of a
storage backend: from a store with the invariant each operation runs as a
transaction on a load of the store and writes its rows in the order of their
keys, the order the selects read them back in. -/
theorem sound (host : Host Outcome) : Storage.Sound (m := SqlRuntime sql host) B host where
  register spec :=
    (h.registerWith_transacts spec).refines (fun _ _ _ ha => Step.register _ spec ha)
      fun _ _ _ _ _ _ ht hc => hc.register ht.1 ht.2
  enroll id unit data :=
    (h.enrollWith_transacts id unit data).refines (fun _ _ _ ha => Step.enroll _ unit data _ ha)
      fun _ _ _ _ _ hst ⟨_, _, hs, hp, hf⟩ hc => by
        have henroll := hc.enroll hst hp hf
        rw [← Store.enroll_ticket henroll, hs] at henroll
        exact henroll
  score id unit arm value :=
    (h.scoreWith_transacts id unit arm value).refines
      (fun _ _ _ ha => Step.score _ unit arm value ha)
      fun _ _ _ _ _ _ ⟨_, hs, hp, hf⟩ hc => hs ▸ hc.score hp hf
  admit id unit :=
    (h.admitWith_transacts id unit).refines (fun _ _ _ ha => Step.admit _ unit ha)
      fun _ _ _ _ _ hst ⟨_, hs, hp, hf⟩ hc => hs ▸ hc.admit hst hp hf
  evaluate id verdicts :=
    (h.evaluateWith_transacts id verdicts).refines (fun _ _ _ ha => Step.evaluate _ _ _ ha.2)
      fun _ _ _ _ _ hst ⟨_, _, hs, hp, hf⟩ hc => by
        have hevaluate := hc.evaluate hst hp hf
        obtain ⟨hid, hverdicts⟩ := Store.evaluate_row hevaluate
        rw [← hid, ← hverdicts, hs] at hevaluate
        exact ⟨hverdicts ▸ List.mergeSort_perm _ _, hevaluate⟩
  resume := h.resumeWith_reads
  read := h.readWith_reads
  resumeResult id d e d' hst hrun := by
    obtain ⟨s, p, evalId, hs, hp, hf, hfresh⟩ := h.resumeWith_result hrun
    exact ⟨evalId, hs ▸ hp.resume hst hf hfresh⟩
  readResult id d v d' _ hrun := by
    obtain ⟨s, p, hs, hp, hf⟩ := h.readWith_result hrun
    exact hs ▸ hp.read hf
  keyFixed := fun d s _ hs => h.keyFixed d s hs

/-! ### The runtime on a session -/

/-- A load of a study under its row lock on a session leaves the store as it
is and returns the stored identity with a load of the study stored under
the identity. -/
theorem loadLockedWith_sound {s : sql.Session} {id : StudyId} {readOnly : Bool}
    {d d' : B.State} {x : StudyId × Store}
    (hrun : B.Runs (loadLockedWith (sql.ops s) id readOnly) d (.ok x) d') :
    B.view d' = B.view d ∧
      ∃ st, st.id = B.key id ∧ x.1 = st.id ∧ (B.view d).LoadsStudy st x.2 :=
  h.loadLockedWith_ok hrun

omit h in
/-- A returning run of an operation of the runtime on a session of the
backend, from a state with the store of the first to a state with the store
of the second, relates the two; a failed run is rolled back with its
transaction and leaves the store as it is. -/
def _root_.Savi.Store.sessionStorage (B : Storage m Error) (sql : SqlBackend m)
    (host : Host Outcome) : Storage (SessionRuntime sql host) Error where
  State := { st : Store // ∃ d, B.view d = st }
  view := Subtype.val
  key := B.key
  Runs x p r p' :=
    match r with
    | .ok a => ∃ s d d', B.view d = p.val ∧ B.view d' = p'.val ∧ B.Runs (x s) d (.ok a) d'
    | .error _ => p' = p

omit [Monad m] [MonadExcept Error m] [TicketSource m] h in
private theorem transactsOn_session {α : Type} {x : SessionRuntime sql host α}
    {t : Store → α → Store → Store → Prop}
    (hx : ∀ s d a d', (B.view d).Invariant → B.Runs (x s) d (.ok a) d' →
      ∃ p p', t (B.view d) a p p' ∧ (B.view d).Commits p p' (B.view d')) :
    TransactsOn (sessionStorage B sql host) x t := by
  intro p r p' hd hrun
  cases r with
  | error e => exact Or.inl ⟨congrArg Subtype.val hrun, fun a ha => nomatch ha⟩
  | ok a =>
    obtain ⟨s, d, d', hv, hv', hrun⟩ := hrun
    have hd' : (B.view d).Invariant := by rw [hv]; exact hd
    obtain ⟨pl, pl', ht, hc⟩ := hx s d a d' hd' hrun
    rw [hv] at ht
    rw [hv, hv'] at hc
    exact Or.inr ⟨a, pl, pl', ht, hc, fun b hb => (Except.ok.inj hb).symm⟩

private theorem session_register (spec : StudySpec) :
    TransactsOn (sessionStorage B sql host) (Runtime.register spec) fun st id p p' =>
      st.LoadsAccount spec.budgetAccount p ∧ p.register host id spec = .ok p' :=
  transactsOn_session fun s d a d' _ hrun => by
    obtain ⟨x, d₁, hx, hbody⟩ := h.bind_ok hrun
    obtain ⟨hv₁, hid⟩ := h.identityWith_run hx
    obtain ⟨ta, tb, tc, rfl⟩ := hid x rfl
    obtain ⟨-, p, p', ht, hc⟩ := h.registerIn_ok hbody
    rw [hv₁] at ht hc
    exact ⟨p, p', ht, hc⟩

private theorem session_enroll (id : StudyId) (unit : UnitId) (data : EnrollmentData) :
    TransactsOn (sessionStorage B sql host) (Runtime.enroll id unit data) fun st e p p' =>
      ∃ s ticket, s.id = B.key id ∧ st.LoadsStudy s p ∧
        p.enroll host s.id unit data ticket = .ok (e, p') :=
  transactsOn_session fun s d a d' hd hrun => by
    obtain ⟨ticket, d₁, hdraw, hop⟩ := h.bind_ok hrun
    have hv₁ := h.runDraw _ _ _ hdraw
    obtain ⟨p, p', ⟨st, hst, hp, hf⟩, hc⟩ := h.studyOpIn_ok (fun _ _ _ _ hf => enroll_under hf)
      (fun _ _ _ _ _ hst hp hf => enroll_ordered hst hp hf) (hv₁ ▸ hd) hop
    rw [hv₁] at hp hc
    exact ⟨p, p', ⟨st, ticket, hst, hp, hf⟩, hc⟩

private theorem session_score (id : StudyId) (unit : UnitId) (arm : Option Arm) (value : Rat) :
    TransactsOn (sessionStorage B sql host) (Runtime.score id unit arm value) fun st _ p p' =>
      ∃ s, s.id = B.key id ∧ st.LoadsStudy s p ∧ p.score host s.id unit arm value = .ok p' :=
  transactsOn_session fun s d a d' hd hrun => by
    obtain ⟨p, p', ⟨st, hst, hp, hf⟩, hc⟩ := h.studyOpIn_ok
      (fun _ _ _ _ hf => (score_under (score_map hf)).1)
      (fun st _ _ _ _ _ _ hf => (score_under (score_map hf)).2 st) hd hrun
    exact ⟨p, p', ⟨st, hst, hp, score_map hf⟩, hc⟩

private theorem session_admit (id : StudyId) (unit : UnitId) :
    TransactsOn (sessionStorage B sql host) (Runtime.admit id unit) fun st x p p' =>
      ∃ s, s.id = B.key id ∧ st.LoadsStudy s p ∧ p.admit host s.id unit = .ok (x, p') :=
  transactsOn_session fun _ _ _ _ hd hrun =>
    h.studyOpIn_ok (fun _ _ _ _ hf => admit_under hf)
      (fun _ _ _ _ _ hst hp hf => admit_ordered hst hp hf) hd hrun

private theorem session_evaluate (id : StudyId) (verdicts : List Verdict) :
    TransactsOn (sessionStorage B sql host) (Runtime.evaluate id verdicts) fun st e p p' =>
      ∃ s evalId, s.id = B.key id ∧ st.LoadsStudy s p ∧
        p.evaluate host s.id (sortVerdicts verdicts) evalId = .ok (e, p') :=
  transactsOn_session fun s d a d' hd hrun => by
    obtain ⟨x, d₁, hx, hbody⟩ := h.bind_ok hrun
    obtain ⟨hv₁, hid⟩ := h.identityWith_run hx
    obtain ⟨ta, tb, tc, rfl⟩ := hid x rfl
    obtain ⟨p, p', ht, hc⟩ := h.evaluateIn_ok (hv₁ ▸ hd) hbody
    rw [hv₁] at ht hc
    exact ⟨p, p', ht, hc⟩

private theorem session_resume {id : StudyId} {s : sql.Session} {d d' : B.State}
    {e : Evaluation}
    (hrun : B.Runs ((Runtime.resume id : SessionRuntime sql host Evaluation) s) d (.ok e) d') :
    B.view d' = B.view d ∧ ∃ st p evalId, st.id = B.key id ∧ (B.view d).LoadsStudy st p ∧
      p.resume host st.id evalId = .ok e ∧
      ((p.evaluation e.id).isNone → (B.view d).evaluation e.id = none) := by
  obtain ⟨x, d₁, hx, hbody⟩ := h.bind_ok hrun
  obtain ⟨hv₁, hid⟩ := h.identityWith_run hx
  obtain ⟨ta, tb, tc, rfl⟩ := hid x rfl
  have key := h.resumeIn_ok hbody
  rw [hv₁] at key
  exact key

/-- Under the contract the runtime on a session meets the contract of a
storage backend on the stores of the backend: from a store with the
invariant each operation that returns ran on a load of the store and wrote
its rows in the order of their keys. -/
theorem sessionSound (host : Host Outcome) : (sessionStorage B sql host).Sound host where
  register spec :=
    (h.session_register spec).refines (fun _ _ _ ha => Step.register _ spec ha)
      fun _ _ _ _ _ _ ht hc => hc.register ht.1 ht.2
  enroll id unit data :=
    (h.session_enroll id unit data).refines (fun _ _ _ ha => Step.enroll _ unit data _ ha)
      fun _ _ _ _ _ hst ⟨_, _, hs, hp, hf⟩ hc => by
        have henroll := hc.enroll hst hp hf
        rw [← Store.enroll_ticket henroll, hs] at henroll
        exact henroll
  score id unit arm value :=
    (h.session_score id unit arm value).refines
      (fun _ _ _ ha => Step.score _ unit arm value ha)
      fun _ _ _ _ _ _ ⟨_, hs, hp, hf⟩ hc => hs ▸ hc.score hp hf
  admit id unit :=
    (h.session_admit id unit).refines (fun _ _ _ ha => Step.admit _ unit ha)
      fun _ _ _ _ _ hst ⟨_, hs, hp, hf⟩ hc => hs ▸ hc.admit hst hp hf
  evaluate id verdicts :=
    (h.session_evaluate id verdicts).refines (fun _ _ _ ha => Step.evaluate _ _ _ ha.2)
      fun _ _ _ _ _ hst ⟨_, _, hs, hp, hf⟩ hc => by
        have hevaluate := hc.evaluate hst hp hf
        obtain ⟨hid, hverdicts⟩ := Store.evaluate_row hevaluate
        rw [← hid, ← hverdicts, hs] at hevaluate
        exact ⟨hverdicts ▸ List.mergeSort_perm _ _, hevaluate⟩
  resume id p r p' hrun := by
    cases r with
    | error e => exact congrArg Subtype.val hrun
    | ok e =>
      obtain ⟨s, d, d', hv, hv', hrun⟩ := hrun
      exact hv'.symm.trans ((h.session_resume hrun).1.trans hv)
  read id p r p' hrun := by
    cases r with
    | error e => exact congrArg Subtype.val hrun
    | ok v =>
      obtain ⟨s, d, d', hv, hv', hrun⟩ := hrun
      exact hv'.symm.trans ((h.studyReadIn_ok hrun).1.trans hv)
  resumeResult id p e p' hst hrun := by
    obtain ⟨s, d, d', hv, -, hrun⟩ := hrun
    obtain ⟨-, st, pl, evalId, hs, hp, hf, hfresh⟩ := h.session_resume hrun
    rw [hv] at hp hfresh
    exact ⟨evalId, hs ▸ hp.resume hst hf hfresh⟩
  readResult id p v p' _ hrun := by
    obtain ⟨s, d, d', hv, -, hrun⟩ := hrun
    obtain ⟨-, st, pl, hs, hp, hf⟩ := h.studyReadIn_ok hrun
    rw [hv] at hp
    exact hs ▸ hp.read hf
  keyFixed p s _ hs := by
    obtain ⟨d, hd⟩ := p.property
    exact h.keyFixed d s (hd ▸ hs)

/-- An enrollment on a session that returns carries the ticket its run drew:
the run is the draw of that ticket and then the enrollment with it on the
session. -/
theorem sessionEnroll_ticket {s : sql.Session} {id : StudyId} {unit : UnitId}
    {data : EnrollmentData} {d d' : B.State} {e : Enrollment}
    (hrun : B.Runs ((Runtime.enroll id unit data : SessionRuntime sql host Enrollment) s)
      d (.ok e) d') :
    ∃ d₁, B.Runs (TicketSource.draw : m Ticket) d (.ok e.ticket) d₁ ∧
      B.Runs (studyOpIn (sql.ops s) host id fun host id st => st.enroll host id unit data e.ticket)
        d₁ (.ok e) d' := by
  obtain ⟨ticket, d₁, hdraw, hop⟩ := h.bind_ok hrun
  have hf : ∃ (sid : StudyId) (p p' : Store),
      p.enroll host sid unit data ticket = .ok (e, p') := by
    obtain ⟨loaded, d₂, -, hbody⟩ := h.bind_ok hop
    obtain ⟨result, d₃, hres, hbody⟩ := h.bind_ok hbody
    obtain ⟨hres, -⟩ := h.ofExcept_ok hres
    obtain ⟨_, d₄, -, hbody⟩ := h.bind_ok hbody
    obtain ⟨rfl, -⟩ := h.pure_ok hbody
    exact ⟨loaded.1, loaded.2, result.2, mapError_ok hres⟩
  obtain ⟨sid, p, p', hf⟩ := hf
  cases Store.enroll_ticket hf
  exact ⟨d₁, hdraw, hop⟩

/-! ### What the programs of a session keep -/

omit h in
/-- `R` relates a state to itself, composes, and relates the states before
and after every returning run of `pure` and of a query of a session. -/
def _root_.Savi.Store.Kept (B : Storage m Error) (sql : SqlBackend m)
    (R : B.State → B.State → Prop) : Prop :=
  (∀ d, R d d) ∧ (∀ d₁ d₂ d₃, R d₁ d₂ → R d₂ d₃ → R d₁ d₃) ∧
    (∀ {α : Type} (a : α) d d', B.Runs (pure a : m α) d (.ok a) d' → R d d') ∧
    ∀ s {α : Type} (x : m α), (sql.ops s).Query x → ∀ d a d', B.Runs x d (.ok a) d' → R d d'

/-- The programs built from the queries of a session, `pure` and `throw`. -/
private inductive Program (q : SqlSession m) : {α : Type} → m α → Prop
  | pure {α : Type} (a : α) : Program q (pure a : m α)
  | throw {α : Type} (e : Error) : Program q (throw e : m α)
  | query {α : Type} {x : m α} (hx : q.Query x) : Program q x
  | bind {α β : Type} {x : m α} {f : α → m β} (hx : Program q x)
      (hf : ∀ a, Program q (f a)) : Program q (x >>= f)

private theorem Program.kept {R : B.State → B.State → Prop} (hR : Kept B sql R)
    {s : sql.Session} {α : Type} {x : m α} (hx : Program (sql.ops s) x) :
    ∀ {d a d'}, B.Runs x d (.ok a) d' → R d d' := by
  induction hx with
  | pure a =>
    intro d b d' hrun
    obtain ⟨rfl, -⟩ := h.pure_ok hrun
    exact hR.2.2.1 _ _ _ hrun
  | throw e => exact fun hrun => (h.throw_ok hrun).elim
  | query hx => exact fun hrun => hR.2.2.2 s _ hx _ _ _ hrun
  | bind _ _ ihx ihf =>
    intro d b d' hrun
    obtain ⟨a, d₁, ha, hrun⟩ := h.bind_ok hrun
    exact hR.2.1 _ _ _ (ihx ha) (ihf a hrun)

section Programs

omit [TicketSource m] h

variable {q : SqlSession m}

private theorem Program.ofExcept {α : Type} (x : Except Error α) :
    Program q (MonadExcept.ofExcept x : m α) := by
  cases x with
  | ok a => exact .pure a
  | error e => exact .throw e

private theorem Program.forM {α : Type} {f : α → m Unit} (hf : ∀ a, Program q (f a))
    (l : List α) : Program q (l.forM f) := by
  induction l with
  | nil => exact .pure ()
  | cons a l ih =>
    rw [forM_cons_eq]
    exact .bind (hf a) fun _ => ih

/-- Decomposes a program into its queries. -/
local macro "program" : tactic =>
  `(tactic| repeat' first
    | exact Program.pure _
    | exact Program.throw _
    | exact Program.ofExcept _
    | exact Program.query (by constructor)
    | apply Program.forM
    | apply Program.bind
    | intro _
    | split)

private theorem program_loadLockedWith (id : StudyId) (readOnly : Bool) :
    Program q (loadLockedWith q id readOnly) := by
  unfold loadLockedWith lockStudyWith loadWith loadStudyWith
  program

private theorem program_writeWith (a : Appended) : Program q (writeWith q a) := by
  unfold writeWith writeStudyWith writeChargeWith writeEnrollmentWith writeScoreWith
    writeAdmissionWith writeExclusionWith writeEvaluationWith writeTerminalWith
  unfold writeComponentWith writeVerdictWith
  program

private theorem program_studyOpIn {α : Type} (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store)) :
    Program q (studyOpIn q host id f) := by
  unfold studyOpIn
  exact .bind (program_loadLockedWith id false) fun _ =>
    .bind (.ofExcept _) fun _ => .bind (program_writeWith _) fun _ => .pure _

private theorem program_registerIn (id : StudyId) (spec : StudySpec) :
    Program q (registerIn q host id spec) := by
  unfold registerIn loadRegistrationWith lockAccountWith
  refine .bind ?_ fun st => ?_
  · unfold loadAccountWith loadChargesWith
    program
  · split
    · exact .throw _
    · exact .bind (program_writeWith _) fun _ => .pure _

private theorem program_checkEvaluationIdWith (id : EvaluationId) :
    Program q (checkEvaluationIdWith q id) := by
  unfold checkEvaluationIdWith
  program

private theorem program_evaluateIn (id : StudyId) (verdicts : List Verdict)
    (evalId : EvaluationId) : Program q (evaluateIn q host id verdicts evalId) := by
  unfold evaluateIn
  refine .bind (program_loadLockedWith id false) fun _ => ?_
  split
  · exact .bind (program_checkEvaluationIdWith _) fun _ => .throw _
  · exact .throw _
  · exact .bind (program_writeWith _) fun _ => .pure _

private theorem program_resumeIn (id : StudyId) (evalId : EvaluationId) :
    Program q (resumeIn q host id evalId) := by
  unfold resumeIn resumeLoadedWith
  refine .bind (program_loadLockedWith id true) fun _ => .bind (.ofExcept _) fun _ => ?_
  split
  · exact .bind (program_checkEvaluationIdWith _) fun _ => .pure _
  · exact .pure _

private theorem program_studyReadIn {α : Type} (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error α) :
    Program q (studyReadIn q host id f) := by
  unfold studyReadIn
  exact .bind (program_loadLockedWith id true) fun _ => .ofExcept _

end Programs

/-- A reflexive, transitive relation on states that every returning run of
`pure` and of a query of a session keeps (`Kept`) relates the states before
and after every returning run of the programs the runtime runs on a session: the load of a
study under its row lock and, under any host, a transition, a registration,
an evaluation, a resumption and a read. -/
theorem kept {R : B.State → B.State → Prop} (hR : Kept B sql R) (s : sql.Session) :
    (∀ id readOnly d x d', B.Runs (loadLockedWith (sql.ops s) id readOnly) d (.ok x) d' →
      R d d') ∧
    ∀ {Outcome : Type} (host : Host Outcome),
      (∀ {α : Type} id (f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store))
        d a d', B.Runs (studyOpIn (sql.ops s) host id f) d (.ok a) d' → R d d') ∧
      (∀ id spec d a d', B.Runs (registerIn (sql.ops s) host id spec) d (.ok a) d' → R d d') ∧
      (∀ id verdicts evalId d a d',
        B.Runs (evaluateIn (sql.ops s) host id verdicts evalId) d (.ok a) d' → R d d') ∧
      (∀ id evalId d a d', B.Runs (resumeIn (sql.ops s) host id evalId) d (.ok a) d' → R d d') ∧
      (∀ {α : Type} id (f : Host Outcome → StudyId → Store → Except Savi.Error α) d a d',
        B.Runs (studyReadIn (sql.ops s) host id f) d (.ok a) d' → R d d') :=
  ⟨fun id readOnly _ _ _ => Program.kept h hR (program_loadLockedWith id readOnly),
    fun _ => ⟨fun id f _ _ _ => Program.kept h hR (program_studyOpIn id f),
      fun id spec _ _ _ => Program.kept h hR (program_registerIn id spec),
      fun id verdicts evalId _ _ _ => Program.kept h hR (program_evaluateIn id verdicts evalId),
      fun id evalId _ _ _ => Program.kept h hR (program_resumeIn id evalId),
      fun id f _ _ _ => Program.kept h hR (program_studyReadIn id f)⟩⟩

end Transactions

end SqlContract

/-! ### The PostgreSQL runtime -/

variable {Outcome : Type}

/-- The storage backend of the PostgreSQL runtime under `env` over a storage
backend of its database programs: a program of the runtime runs as the
database program it is under `env`. -/
def Postgres.storage (B : Storage DbM Error) (env : Env Outcome) :
    Storage (Postgres Outcome) Error where
  State := B.State
  view := B.view
  key := B.key
  Runs x d r d' := B.Runs (ReaderT.run x env) d r d'

/-- The contract of the generated queries and the transactions of the
PostgreSQL runtime under `env`, its tickets drawn by `env.draw`. -/
def Postgres.Contract (B : Storage DbM Error) (env : Env Outcome) : Prop :=
  @SqlContract DbM _ _ (Postgres.ticketSource env) B (Postgres.sqlBackend env.conn)

/-- Under the contract of its queries the PostgreSQL runtime meets the
contract of a storage backend. -/
theorem Postgres.sound_of_contract {B : Storage DbM Error} {env : Env Outcome}
    (h : Postgres.Contract B env) : (Postgres.storage B env).Sound env.host :=
  letI := Postgres.ticketSource env
  let t := SqlContract.sound h env.host
  { register := t.register
    enroll := t.enroll
    score := t.score
    admit := t.admit
    evaluate := t.evaluate
    resume := t.resume
    read := t.read
    resumeResult := t.resumeResult
    readResult := t.readResult
    keyFixed := t.keyFixed }

end Store

end Savi
