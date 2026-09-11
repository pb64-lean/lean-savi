select e.ordinal
from (
  select ordinal, row_number() over (order by ordinal) - 1 as expected
  from savi.enrollments
  where study_id = $1
) as e
where e.ordinal <> e.expected
order by e.ordinal;
