-- The schema of the persistence layer and its closed sets. The ten tables of
-- specification section 5 live in the schema `savi`, which the generated
-- database library names. The sets the specification writes as
-- `check (column in (...))` are enumerated types with exactly the
-- specification's labels: the generator models enum equality and not text
-- membership, and an enumerated column refuses every other value as the
-- check would.
create schema savi;

create type savi.study_status as enum ('active', 'terminal');
create type savi.arm as enum ('baseline', 'candidate');
create type savi.decision as enum ('continue', 'reject_null', 'vetoed', 'exhausted');
