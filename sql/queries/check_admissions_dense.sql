select a.position
from (
  select position, row_number() over (order by position) - 1 as expected
  from savi.admissions
  where study_id = $1
) as a
where a.position <> a.expected
order by a.position;
