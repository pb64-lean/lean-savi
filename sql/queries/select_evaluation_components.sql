select c.evaluation_id, c.component, c.wealth_numerator, c.wealth_denominator
from savi.evaluation_components as c
join savi.evaluations as e on e.id = c.evaluation_id
where e.study_id = $1
order by e.prefix_length, e.evaluated_at, e.id, c.component;
