insert into savi.studies (id, specification, specification_digest, score_digest, status,
  terminal_evaluation, registered_at)
values ($1, $2, $3, $4, 'active', null, now())
on conflict (id) do nothing;
