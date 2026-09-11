select a.position, a.unit_id
from savi.admissions as a
join savi.exclusions as x on x.study_id = a.study_id and x.unit_id = a.unit_id
where a.study_id = $1
order by a.position;
