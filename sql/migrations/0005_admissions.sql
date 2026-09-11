-- admissions: the accepted prefix. `admissions_pkey` keys the position,
-- dense from 0 by the writer (checked by `admissionsDense`), the order
-- `acceptedPrefix_append` appends in; `admissions_study_id_unit_id_key` is
-- one admission per unit (`Store.Invariant.admissionsDistinct`, the refusal
-- `alreadyAdmitted`) and, with `exclusions_pkey`, one half of
-- `admit_excludes_disjoint`; `admissions_study_id_unit_id_fkey` is that
-- every admitted unit is enrolled (`Store.Invariant.admissionsEnrolled`);
-- that it is scored is checked by `admissionsScored`.
create table savi.admissions (
  study_id uuid not null,
  position bigint not null,                      -- dense from 0; the accepted prefix order
  unit_id  text not null,
  constraint admissions_pkey primary key (study_id, position),
  constraint admissions_study_id_unit_id_key unique (study_id, unit_id),
  constraint admissions_study_id_unit_id_fkey foreign key (study_id, unit_id)
    references savi.enrollments (study_id, unit_id),
  constraint admissions_position_check check (position >= 0)
);
