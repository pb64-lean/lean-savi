-- exclusions: a unit excluded by a registered rule. `exclusions_pkey` is one
-- exclusion per unit (`Store.Invariant.exclusionsDistinct`);
-- `exclusions_study_id_unit_id_fkey` is that every excluded unit is enrolled
-- (`Store.Invariant.exclusionsEnrolled`). That no unit is both admitted and
-- excluded (`admit_excludes_disjoint`) is the writer's order, checked by
-- `admittedNotExcluded`.
create table savi.exclusions (
  study_id uuid not null,
  unit_id  text not null,
  rule     text not null,                        -- a registered exclusion rule name
  constraint exclusions_pkey primary key (study_id, unit_id),
  constraint exclusions_study_id_unit_id_fkey foreign key (study_id, unit_id)
    references savi.enrollments (study_id, unit_id)
);
