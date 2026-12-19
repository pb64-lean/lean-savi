select d.seq
from savi.protocol_deliveries as d
where not exists (
  select 1
  from savi.enrollments as e
  join savi.protocol_studies as s on s.study_id = e.study_id
  where e.study_id = d.study_id and e.unit_id = d.unit_id
)
order by d.seq;
