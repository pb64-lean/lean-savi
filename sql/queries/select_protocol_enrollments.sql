select e.study_id, e.ordinal, e.unit_id
from savi.enrollments as e
join savi.protocol_studies as s on s.study_id = e.study_id
order by e.study_id, e.ordinal;
