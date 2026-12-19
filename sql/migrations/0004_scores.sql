-- scores: one clipped score, or e-factor, per unit and arm.
-- `scores_study_id_unit_id_arm_key` is one value per unit and arm
-- (`Store.Invariant.scoresDistinct`, refusal `alreadyScored`). Null arms count as equal.
-- `scores_study_id_unit_id_fkey` requires a matching enrollment
-- (`Store.Invariant.scoresEnrolled`, refusal `notEnrolled`).
-- The certified assigned bound uses fresh ticket draws to establish
-- `AssignmentExogenous` for `ipw_efactorNull` and requires release before exposure.
-- The trigger `scores_positive_denominator` (0012) requires a positive denominator.
create table savi.scores (
  study_id          uuid not null,
  unit_id           text not null,
  arm               savi.arm,                    -- null except `paired`
  value_numerator   numeric not null,            -- the clipped score, or the e-factor
  value_denominator numeric not null,
  clipped           boolean not null,            -- the stored value differs from the host's
  constraint scores_study_id_unit_id_arm_key unique nulls not distinct (study_id, unit_id, arm),
  constraint scores_study_id_unit_id_fkey foreign key (study_id, unit_id)
    references savi.enrollments (study_id, unit_id)
);
