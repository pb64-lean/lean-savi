select coalesce(a.study_id, e.study_id) as study_id, coalesce(a.ordinal, e.ordinal) as ordinal
from savi.protocol_allocations as a
full join (
  select e.study_id, e.ordinal, e.unit_id
  from savi.enrollments as e
  join savi.protocol_studies as s on s.study_id = e.study_id
) as e on e.study_id = a.study_id and e.ordinal = a.ordinal
where a.unit_id is distinct from e.unit_id
order by 1, 2;
