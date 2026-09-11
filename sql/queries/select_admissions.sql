select position, unit_id
from savi.admissions
where study_id = $1
order by position;
