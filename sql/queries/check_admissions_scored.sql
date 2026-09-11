select a.position, a.unit_id
from savi.admissions as a
join savi.studies as s on s.id = a.study_id
where a.study_id = $1
  and not (
    case s.specification ->> 'design'
      when 'paired' then
        exists (select 1 from savi.scores as b
                where b.study_id = a.study_id and b.unit_id = a.unit_id and b.arm = 'baseline')
        and exists (select 1 from savi.scores as c
                    where c.study_id = a.study_id and c.unit_id = a.unit_id and c.arm = 'candidate')
      else
        exists (select 1 from savi.scores as r
                where r.study_id = a.study_id and r.unit_id = a.unit_id and r.arm is null)
    end)
order by a.position;
