select e.ordinal
from savi.enrollments as e
join savi.studies as s on s.id = e.study_id
cross join lateral (
  select (s.specification -> 'selection' -> 'ratio' ->> 'num')::numeric as num,
         (s.specification -> 'selection' -> 'ratio' ->> 'den')::numeric as den
) as ratio
where e.study_id = $1
  and e.selected <> (case when ratio.num is null then true
                          else e.ticket * ratio.den < ratio.num * 9007199254740992 end)
order by e.ordinal;
