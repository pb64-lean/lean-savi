with committed as (
  select e.unit_id, row_number() over (order by e.ordinal) - 1 as position
  from savi.enrollments as e
  where e.study_id = $1 and e.selected
    and not exists (
      select 1 from savi.exclusions as x
      where x.study_id = e.study_id and x.unit_id = e.unit_id
    )
), admitted as (
  select position, unit_id, row_number() over (order by position) - 1 as expected
  from savi.admissions
  where study_id = $1
)
select a.position, a.unit_id
from admitted as a
left join committed as c on c.position = a.position
where a.position <> a.expected or a.unit_id is distinct from c.unit_id
order by a.position;
