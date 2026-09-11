-- enrollments: the ticket, selection, arm and propensity of a unit, written
-- once at enrollment. `enrollments_pkey` keys the ordinal, dense from 0 by
-- the writer (checked by `enrollmentsDense`); `enrollments_study_id_unit_id_key`
-- is one enrollment per unit (`Store.Invariant.unitsDistinct`, the refusal
-- `duplicateUnit`); `enrollments_study_id_fkey` is that every enrollment
-- names a registered study (`Store.Invariant.enrollmentsRegistered`);
-- `enrollments_ticket_check` is the ticket space `[0, 2^53)`;
-- `enrollments_ordinal_check` is the ordinal's domain. That an arm is
-- recorded exactly with a propensity whose denominator is positive is the
-- trigger `enrollments_arm_propensity` (0012).
create table savi.enrollments (
  study_id               uuid not null,
  ordinal                bigint not null,        -- dense from 0
  unit_id                text not null,
  ticket                 bigint not null,
  selected               boolean not null,
  arm                    savi.arm,
  propensity_numerator   numeric,
  propensity_denominator numeric,
  constraint enrollments_pkey primary key (study_id, ordinal),
  constraint enrollments_study_id_unit_id_key unique (study_id, unit_id),
  constraint enrollments_study_id_fkey foreign key (study_id) references savi.studies (id),
  constraint enrollments_ordinal_check check (ordinal >= 0),
  constraint enrollments_ticket_check check (ticket >= 0 and ticket < 9007199254740992)
);
