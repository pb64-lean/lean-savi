select v.evaluation_id, v.condition, v.holds, v.inputs_digest
from savi.verdicts as v
join savi.evaluations as e on e.id = v.evaluation_id
where e.study_id = $1
order by e.prefix_length, e.evaluated_at, e.id, v.condition collate "C";
