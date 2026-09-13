# Roadmap

lean-savi implements the specification in [`spec.tex`](spec.tex) in phases;
the specification is at version 1.2, revised against the finished library so
that the specification and the implementation agree. Each phase is a
checkpoint: `bazel build //...` and `bazel test //...` pass,
every public theorem of the phase is named in an axiom check, and the
statements the phase had to restate are recorded in
[`deviations.md`](deviations.md).

## Phase 0: scaffold

Landed: commit aff0b11 (Phase 0).

The Bazel module with its public dependency pins, the Lean release chosen by
the Mathlib pin, the Mathlib cache materialized without a source fallback, an
empty facade, continuous integration, community files and repository
guidance.

## Phase 1: core mathematics

Landed: commit 74aba48 (Phase 1).

`clip`, `betFactor`, the designs, the per-unit input, `efactor`,
`componentWealth`, `evidence`, verdicts, decisions and `decide`, with the
theorems `betFactor_nonneg`, `clip_abs_le`, `componentWealth_append`,
`evidence_append`, `rejectNull_implies_verdicts`,
`rejectNull_implies_window` and `decide_exhausted_iff`, and unit tests on
exact rationals.

## Phase 2: specification

Landed: commit 32e27eb (Phase 2).

The study specification, its validity as a proposition and as a decidable
check that agrees with it, the stake policies including the constant grid,
selection, allocation, exclusion scopes and rules, conditions, the host's
valuation and ticket source, and the assignment functions, with
`selection_deterministic`, `allocation_within_floor` and
`armOf_ticket_bound`.

## Phase 3: theory

Landed: commit 7702ecb, c872ae5, ecba9de, 2fa566d and the review ceee9ae (Phase 3).

The nulls for e-factor sequences, score designs and counterfactual designs,
assignment exogeneity, and the theorems `betFactor_efactorNull`,
`product_supermartingale`, `mixture_supermartingale`, `ville`,
`anytime_typeI_le`, `ipw_efactorNull`, `crossingIndex_expectation_le`,
`notCrossed_by_max_le` and `expected_falseRejections_le` over Mathlib's
filtrations, conditional expectations and supermartingales. This is where the
specification's proposals need the most restatement: the filtration,
adaptedness and integrability hypotheses that Mathlib's definitions require
are made explicit under the specification's names.

## Phase 4: runtime

Landed: commit fdb5c3d and the review bff0bad (Phase 4).

The store relations, an in-memory store, the operations `register`,
`enroll`, `score`, `admit`, `evaluate`, `resume` and `read`, the digest-keyed
evaluation cache, canonical serialization and digests, with
`acceptedPrefix_append`, `evaluate_cache_eq`, `resume_eq`,
`admit_excludes_disjoint`, `arms_from_tickets`, `evaluation_binds_spec`,
`terminal_absorbing`, and the preservation of `enrollmentsDense`,
`admissionsScored` and `valuationFixed` by every operation.

## Phase 5: persistence

Landed: commit b2007e9 (Phase 5).

The schema of the specification as migrations, one query per operation and
per run-checkable predicate, a generated checked database library, a
PostgreSQL store, and a live test driving the runtime end to end against a
transient database, with the database constraints listed next to the theorem
each one discharges.

## Phase 6: removed

The request and response encoding and HTTP binding are removed from the
library, together with the `Savi.Service` namespace and its tests. The
seven operations remain the direct `Runtime` interface of section 8.

## Phase 7: assurance and documentation

Landed: the final commit of the series.

The consolidated axiom check over the whole facade, the README theorem
inventory and deviations, and the downstream fixture.

## Specification 1.1

Landed with the phases: the specification revised against the library, every
signature in it the implementation's, its revision notes listing the ten
corrections that building the library found, and the deviations file
reconciled with it.

## Specification 1.2

The specification describes the in-process library, with section 8 stating
the direct `Runtime` interface. The mathematical statements and persistence
invariants of version 1.1 are retained.
