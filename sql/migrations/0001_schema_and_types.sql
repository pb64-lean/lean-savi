-- The persistence tables live in the schema `savi`, which the generated
-- database library names. Closed sets use enumerated types: the generator
-- models enum equality rather than text membership checks.
create schema savi;

create type savi.study_status as enum ('active', 'terminal');
create type savi.arm as enum ('baseline', 'candidate');
create type savi.decision as enum ('continue', 'reject_null', 'vetoed', 'exhausted');
