-- scores: one clipped score, or e-factor, per unit and arm.
-- `scores_study_id_unit_id_arm_key` is one value per unit and arm
-- (`Store.Invariant.scoresDistinct`, the refusal `alreadyScored`; nulls not
-- distinct, so one row without an arm); `scores_study_id_unit_id_fkey` is
-- that a score row cannot exist without its enrollment row, the exogeneity
-- of the assignment that `AssignmentExogenous` and `ipw_efactorNull` need
-- (`Store.Invariant.scoresEnrolled`, the refusal `notEnrolled`). The
-- positive denominator is the trigger `scores_positive_denominator` (0012).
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
