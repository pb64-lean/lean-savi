insert into savi.evaluations (id, study_id, prefix_length, prefix_digest, evidence_numerator,
  evidence_denominator, decision, runtime_digest, evaluated_at)
values ($1, $2, $3, $4, $5, $6, $7, $8, now())
on conflict (id) do nothing;
