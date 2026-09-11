select id, prefix_length, prefix_digest, evidence_numerator, evidence_denominator, decision,
  runtime_digest
from savi.evaluations
where study_id = $1
order by prefix_length, evaluated_at, id;
