-- studies: the registered specification, never updated; the status moves
-- forward once. `studies_pkey` is the distinctness of study identities
-- (`Store.Invariant.studiesDistinct`, the refusal `duplicateStudy`). The
-- immutability of the specification and the digests and the single
-- forward move of the status are enforced by the trigger
-- `studies_forward_once` (0012), the foreign key from `terminal_evaluation`
-- to `evaluations` by 0013, once that table exists.
create table savi.studies (
  id                   uuid not null,
  specification        jsonb not null,           -- the registered StudySpec, never updated
  specification_digest bytea not null,
  score_digest         bytea not null,           -- identity of the host's value function
  status               savi.study_status not null,
  terminal_evaluation  uuid,                     -- set once, when status becomes terminal
  registered_at        timestamptz not null,
  constraint studies_pkey primary key (id)
);
