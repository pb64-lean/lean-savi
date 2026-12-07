-- evaluations: the log of evaluations, keyed by the prefix digest.
-- `evaluations_pkey` is the distinctness of evaluation identities
-- (`Store.Invariant.evaluationIdsDistinct`, the refusal
-- `duplicateEvaluation`); `evaluations_study_id_prefix_length_runtime_digest_key`
-- is one evaluation per prefix length and build (the cache key of
-- `evaluate_cache_eq` and `resume_eq`; the refusal `alreadyEvaluated` is
-- stricter, one per prefix length); `evaluations_study_id_fkey` is that
-- every evaluation names a registered study
-- (`Store.Invariant.evaluationsRegistered`, `evaluation_binds_spec`);
-- `evaluations_prefix_length_check` is the prefix length's domain. The
-- positive denominator is the trigger `evaluations_positive_denominator`
-- (0012).
create table savi.evaluations (
  id                   uuid not null,
  study_id             uuid not null,
  prefix_length        bigint not null,
  prefix_digest        bytea not null,
  evidence_numerator   numeric not null,
  evidence_denominator numeric not null,
  decision             savi.decision not null,
  runtime_digest       bytea not null,           -- identity of the library build
  evaluated_at         timestamptz not null,
  constraint evaluations_pkey primary key (id),
  constraint evaluations_study_id_id_key unique (study_id, id),
  constraint evaluations_study_id_prefix_length_runtime_digest_key
    unique (study_id, prefix_length, runtime_digest),
  constraint evaluations_study_id_fkey foreign key (study_id) references savi.studies (id),
  constraint evaluations_prefix_length_check check (prefix_length >= 0)
);
