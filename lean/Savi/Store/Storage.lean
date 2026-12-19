import Savi.Store.Frame
import Savi.Store.Postgres

/-!
# The PostgreSQL runtime as a storage backend

A runtime whose operations run as transactions on loads of a store meets the
contract of a storage backend. The PostgreSQL runtime does so under the
obligations of `Postgres.Faithful`.
-/

namespace Savi

variable {Outcome : Type} {m : Type → Type} {ε : Type}

namespace Storage

/-- Every run of `x` rolls back, or commits a transition `t` of a load of the store and returns
only what it committed. -/
def Transacts (B : Storage m ε) {α : Type} (x : m α) (t : Store → α → Store → Store → Prop) :
    Prop :=
  ∀ d r d', B.Runs x d r d' →
    (B.view d' = B.view d ∧ ∀ a, r ≠ .ok a) ∨
      ∃ a p p', t (B.view d) a p p' ∧ Store.Commits (B.view d) p p' (B.view d') ∧
        ∀ b, r = .ok b → b = a

private theorem Transacts.refines {B : Storage m ε} {host : Host Outcome} {α : Type} {x : m α}
    {t : Store → α → Store → Store → Prop} {u : α → Store → Store → Prop}
    (hx : B.Transacts x t) (hu : ∀ a st st', u a st st' → Step host st st')
    (h : ∀ st a p p' st', st.Invariant → t st a p p' → Store.Commits st p p' st' → u a st st') :
    B.Refines host x u := by
  intro d r d' hd hrun
  rcases hx d r d' hrun with ⟨hst, hr⟩ | ⟨a, p, p', ht, hc, hr⟩
  · cases r with
    | ok b => exact absurd rfl (hr b)
    | error e => exact Or.inl hst
  · have ha := h _ a p p' _ hd ht hc
    cases r with
    | ok b => exact hr b rfl ▸ ha
    | error e => exact Or.inr (hu a _ _ ha)

variable [Monad m] [Runtime m]

/-- The operations of a runtime over the backend run as transactions on loads of its store
under `host`. -/
structure Transactional (B : Storage m ε) (host : Host Outcome) : Prop where
  /-- `register` commits a registration under a drawn identity on a load of the account. -/
  register : ∀ spec, B.Transacts (Runtime.register spec) fun st id p p' =>
    Store.LoadsAccount st spec.budgetAccount p ∧ p.register host id spec = .ok p'
  /-- `enroll` commits an enrollment under a drawn ticket on a load of the study. -/
  enroll : ∀ id unit data, B.Transacts (Runtime.enroll id unit data) fun st e p p' =>
    ∃ s ticket, s.id = B.key id ∧ Store.LoadsStudy st s p ∧
      p.enroll host s.id unit data ticket = .ok (e, p')
  /-- `score` commits a score on a load of the study. -/
  score : ∀ id unit arm value, B.Transacts (Runtime.score id unit arm value) fun st _ p p' =>
    ∃ s, s.id = B.key id ∧ Store.LoadsStudy st s p ∧ p.score host s.id unit arm value = .ok p'
  /-- `admit` commits an admission on a load of the study. -/
  admit : ∀ id unit, B.Transacts (Runtime.admit id unit) fun st x p p' =>
    ∃ s, s.id = B.key id ∧ Store.LoadsStudy st s p ∧ p.admit host s.id unit = .ok (x, p')
  /-- `evaluate` commits an evaluation of the sorted verdicts under a drawn identity on a load
  of the study. -/
  evaluate : ∀ id verdicts, B.Transacts (Runtime.evaluate id verdicts) fun st e p p' =>
    ∃ s evalId, s.id = B.key id ∧ Store.LoadsStudy st s p ∧
      p.evaluate host s.id (Store.sortVerdicts verdicts) evalId = .ok (e, p')
  /-- `resume` leaves the store as it is. -/
  resume : ∀ id, B.Reads (Runtime.resume id)
  /-- `read` leaves the store as it is. -/
  read : ∀ id, B.Reads (Runtime.read id)
  /-- `resume` runs on a load and checks a rebuilt evaluation's identity across the store. -/
  resumeResult : ∀ id d e d', B.Runs (Runtime.resume id) d (.ok e) d' →
    ∃ s p evalId, s.id = B.key id ∧ Store.LoadsStudy (B.view d) s p ∧
      p.resume host s.id evalId = .ok e ∧
      ((p.evaluation e.id).isNone → (B.view d).evaluation e.id = none)
  /-- `read` returns the view of a load of the study. -/
  readResult : ∀ id d v d', B.Runs (Runtime.read id) d (.ok v) d' →
    ∃ s p, s.id = B.key id ∧ Store.LoadsStudy (B.view d) s p ∧ p.read s.id = .ok v
  /-- Every registered study's identity is a fixed point of `B.key`. -/
  keyFixed : ∀ d s, (B.view d).Invariant → s ∈ (B.view d).studies → B.key s.id = s.id

variable {B : Storage m ε} {host : Host Outcome}

/-- A runtime whose operations run as transactions on loads meets the contract of a storage
backend. -/
theorem Transactional.sound (h : B.Transactional host) : B.Sound host where
  register spec := (h.register spec).refines (fun _ _ _ ha => Step.register _ spec ha)
    fun _ _ _ _ _ _ ht hc => hc.register ht.1 ht.2
  enroll id unit data :=
    (h.enroll id unit data).refines (fun _ _ _ ha => Step.enroll _ unit data _ ha)
      fun _ _ _ _ _ hst ⟨_, _, hs, hp, hf⟩ hc => by
        have henroll := hc.enroll hst hp hf
        rw [← Store.enroll_ticket henroll, hs] at henroll
        exact henroll
  score id unit arm value :=
    (h.score id unit arm value).refines (fun _ _ _ ha => Step.score _ unit arm value ha)
      fun _ _ _ _ _ _ ⟨_, hs, hp, hf⟩ hc => hs ▸ hc.score hp hf
  admit id unit := (h.admit id unit).refines (fun _ _ _ ha => Step.admit _ unit ha)
    fun _ _ _ _ _ hst ⟨_, hs, hp, hf⟩ hc => hs ▸ hc.admit hst hp hf
  evaluate id verdicts :=
    (h.evaluate id verdicts).refines (fun _ _ _ ha => Step.evaluate _ _ _ ha.2)
      fun _ _ _ _ _ hst ⟨_, _, hs, hp, hf⟩ hc => by
        have hevaluate := hc.evaluate hst hp hf
        obtain ⟨hid, hverdicts⟩ := Store.evaluate_row hevaluate
        rw [← hid, ← hverdicts, hs] at hevaluate
        exact ⟨hverdicts ▸ List.mergeSort_perm _ _, hevaluate⟩
  resume := h.resume
  read := h.read
  resumeResult id d e d' hst hrun := by
    obtain ⟨s, p, evalId, hs, hp, hf, hfresh⟩ := h.resumeResult id d e d' hrun
    exact ⟨evalId, hs ▸ hp.resume hst hf hfresh⟩
  readResult id d v d' _ hrun := by
    obtain ⟨s, p, hs, hp, hf⟩ := h.readResult id d v d' hrun
    exact hs ▸ hp.read hf
  keyFixed := h.keyFixed

end Storage

namespace Store

/-- The modeling assumption on the PostgreSQL runtime under `env`: its operations run on `B` as
transactions on loads of the store its database holds. -/
def Postgres.Faithful (B : Storage (Postgres Outcome) Error) (env : Env Outcome) : Prop :=
  B.Transactional env.host

/-- The PostgreSQL runtime meets the contract of a storage backend under `Postgres.Faithful`. -/
theorem Postgres.sound {B : Storage (Postgres Outcome) Error} {env : Env Outcome}
    (h : Postgres.Faithful B env) : B.Sound env.host :=
  Storage.Transactional.sound h

end Store

end Savi
