select s.id, s.specification, s.specification_digest,
  (select count(*) from savi.evaluations as e where e.study_id = p.id) as evaluations
from (select $1::uuid as id) as p
left join savi.studies as s on s.id = p.id;
