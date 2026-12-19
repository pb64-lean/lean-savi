-- The journal of the certified protocol (`Savi.Protocol.Journal`): the
-- source offers, the releases, the registered studies with their
-- allocations, the commitment log and the finalized outcomes. Every writing
-- move of the protocol locks the single row of `protocol_lock` first, so
-- writers of the journal are linearized, and writes its journal rows in the
-- transaction that writes its runtime rows.

-- protocol_lock: one row, locked `for update` by every writing move.
create table savi.protocol_lock (
  id integer not null,
  constraint protocol_lock_pkey primary key (id),
  constraint protocol_lock_id_check check (id = 1)
);
insert into savi.protocol_lock (id) values (1);

-- protocol_offers: the source observations by arrival (`Journal.offers`).
-- `protocol_offers_pkey` keys the source index, dense from 0 by the writer
-- (checked by `check_protocol_offers_dense.sql`); `protocol_offers_unit_id_key`
-- is that the source never reissues a unit at a new index. The data is a
-- JSON array of name and value pairs, which keeps their order and repeats.
create table savi.protocol_offers (
  source_idx bigint not null,                    -- dense from 0
  unit_id    text not null,
  data       jsonb not null,
  constraint protocol_offers_pkey primary key (source_idx),
  constraint protocol_offers_unit_id_key unique (unit_id),
  constraint protocol_offers_source_idx_check check (source_idx >= 0)
);

-- protocol_releases: the units whose intake has closed, in order of first
-- release (`Journal.released`). `protocol_releases_unit_id_key` is one
-- release per unit (`Journal.releaseUnit`).
create table savi.protocol_releases (
  seq     bigint not null,                       -- dense from 0
  unit_id text not null,
  constraint protocol_releases_pkey primary key (seq),
  constraint protocol_releases_unit_id_key unique (unit_id),
  constraint protocol_releases_seq_check check (seq >= 0)
);

-- protocol_studies: the registration cursor and the pause flag of a
-- registered study (`StudyMeta.sourceStart`, `StudyMeta.paused`). Only the
-- pause flag is updated (the trigger `protocol_studies_pause_only`).
create table savi.protocol_studies (
  study_id     uuid not null,
  source_start bigint not null,
  paused       boolean not null,
  constraint protocol_studies_pkey primary key (study_id),
  constraint protocol_studies_study_id_fkey foreign key (study_id) references savi.studies (id),
  constraint protocol_studies_source_start_check check (source_start >= 0)
);

-- protocol_allocations: the allocation records of a study in enrollment
-- order (`StudyMeta.allocations`), each naming its offer by source index.
-- `protocol_allocations_pkey` keys the ordinal, dense from 0 by the writer;
-- `protocol_allocations_study_id_unit_id_key` is one allocation per unit.
create table savi.protocol_allocations (
  study_id          uuid not null,
  ordinal           bigint not null,             -- dense from 0
  unit_id           text not null,
  source_idx        bigint not null,
  allocation_prefix bigint not null,             -- the accepted input count at enrollment
  delivery_count    bigint not null,             -- the disclosure boundary at enrollment
  constraint protocol_allocations_pkey primary key (study_id, ordinal),
  constraint protocol_allocations_study_id_unit_id_key unique (study_id, unit_id),
  constraint protocol_allocations_study_id_fkey foreign key (study_id)
    references savi.protocol_studies (study_id),
  constraint protocol_allocations_source_idx_fkey foreign key (source_idx)
    references savi.protocol_offers (source_idx),
  constraint protocol_allocations_ordinal_check check (ordinal >= 0),
  constraint protocol_allocations_allocation_prefix_check check (allocation_prefix >= 0),
  constraint protocol_allocations_delivery_count_check check (delivery_count >= 0)
);

-- protocol_commitments: registrations and allocations in the order studies
-- register and enroll (`Journal.commitments`). The kind is `registration`
-- or `allocation`; a registration carries its source cursor, an allocation
-- the ordinal of its record (the trigger `protocol_commitments_kind`: the
-- generator models no text membership check).
-- `protocol_commitments_allocation_fkey` is that an allocation commitment
-- names a stored allocation of its study, so `select_protocol_commitments.sql`
-- joins every allocation commitment with its record. The key is matched
-- simply: a registration, whose ordinal is null, names no allocation.
create table savi.protocol_commitments (
  seq                bigint not null,            -- dense from 0
  study_id           uuid not null,
  kind               text not null,
  source_start       bigint,
  allocation_ordinal bigint,
  constraint protocol_commitments_pkey primary key (seq),
  constraint protocol_commitments_study_id_fkey foreign key (study_id)
    references savi.protocol_studies (study_id),
  constraint protocol_commitments_allocation_fkey foreign key (study_id, allocation_ordinal)
    references savi.protocol_allocations (study_id, ordinal),
  constraint protocol_commitments_seq_check check (seq >= 0)
);

-- protocol_deliveries: the authoritative final outcomes in order of
-- arrival (`Journal.deliveries`), the outcome in the host's encoding.
-- `protocol_deliveries_study_id_unit_id_arm_key` is one finalization per
-- study, unit and source arm (`Journal.deliveredOutcomes`). Null arms count
-- as equal.
create table savi.protocol_deliveries (
  seq      bigint not null,                      -- dense from 0
  study_id uuid not null,
  unit_id  text not null,
  arm      savi.arm,
  outcome  bytea not null,
  constraint protocol_deliveries_pkey primary key (seq),
  constraint protocol_deliveries_study_id_unit_id_arm_key
    unique nulls not distinct (study_id, unit_id, arm),
  constraint protocol_deliveries_study_id_fkey foreign key (study_id) references savi.studies (id),
  constraint protocol_deliveries_seq_check check (seq >= 0)
);

-- The journal is appended and never updated (`Protocol.Extends`).
create trigger protocol_lock_append_only before update on savi.protocol_lock
  for each row execute function savi.append_only();
create trigger protocol_offers_append_only before update on savi.protocol_offers
  for each row execute function savi.append_only();
create trigger protocol_releases_append_only before update on savi.protocol_releases
  for each row execute function savi.append_only();
create trigger protocol_allocations_append_only before update on savi.protocol_allocations
  for each row execute function savi.append_only();
create trigger protocol_commitments_append_only before update on savi.protocol_commitments
  for each row execute function savi.append_only();
create trigger protocol_deliveries_append_only before update on savi.protocol_deliveries
  for each row execute function savi.append_only();

-- protocol_studies: the identity and the registration cursor never change
-- (`Extends.metadata`); the pause flag moves either way.
create function savi.protocol_studies_pause_only() returns trigger
language plpgsql as $$
begin
  if new.study_id <> old.study_id or new.source_start <> old.source_start then
    raise exception 'only the pause flag of a protocol study is updated'
      using errcode = 'integrity_constraint_violation';
  end if;
  return new;
end;
$$;
create trigger protocol_studies_pause_only before update on savi.protocol_studies
  for each row execute function savi.protocol_studies_pause_only();

-- protocol_commitments: a registration records its source cursor and no
-- ordinal, an allocation the ordinal of its record and no cursor.
create function savi.protocol_commitments_kind() returns trigger
language plpgsql as $$
begin
  if new.kind = 'registration' then
    if new.source_start is null or new.source_start < 0 or new.allocation_ordinal is not null then
      raise exception 'a registration commitment records its source cursor alone'
        using errcode = 'check_violation';
    end if;
  elsif new.kind = 'allocation' then
    if new.source_start is not null or new.allocation_ordinal is null
       or new.allocation_ordinal < 0 then
      raise exception 'an allocation commitment records its ordinal alone'
        using errcode = 'check_violation';
    end if;
  else
    raise exception 'a commitment is a registration or an allocation, got %', new.kind
      using errcode = 'check_violation';
  end if;
  return new;
end;
$$;
create trigger protocol_commitments_kind before insert or update on savi.protocol_commitments
  for each row execute function savi.protocol_commitments_kind();
