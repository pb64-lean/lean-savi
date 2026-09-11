-- verdicts: the host's verdict on each registered condition at an
-- evaluation, stored verbatim. `verdicts_pkey` is one verdict per condition
-- (`rejectNull_implies_verdicts`, with the refusal `verdictsMismatch`);
-- `verdicts_evaluation_id_fkey` is that every verdict belongs to a stored
-- evaluation.
create table savi.verdicts (
  evaluation_id uuid not null,
  condition     text not null,                   -- a registered condition name
  holds         boolean not null,
  inputs_digest bytea not null,
  constraint verdicts_pkey primary key (evaluation_id, condition),
  constraint verdicts_evaluation_id_fkey foreign key (evaluation_id) references savi.evaluations (id)
);
