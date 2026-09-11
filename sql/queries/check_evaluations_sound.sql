select e.id, e.prefix_length, e.prefix_digest, e.evidence_numerator, e.evidence_denominator,
  (select array_agg(c.component order by c.component)
   from savi.evaluation_components as c where c.evaluation_id = e.id) as components,
  (select array_agg(c.wealth_numerator order by c.component)
   from savi.evaluation_components as c where c.evaluation_id = e.id) as wealth_numerators,
  (select array_agg(c.wealth_denominator order by c.component)
   from savi.evaluation_components as c where c.evaluation_id = e.id) as wealth_denominators
from savi.evaluations as e
where e.study_id = $1
order by e.prefix_length, e.evaluated_at, e.id;
