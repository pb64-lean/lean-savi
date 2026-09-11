select e.ordinal
from savi.enrollments as e
join savi.studies as s on s.id = e.study_id
cross join lateral (
  select (s.specification -> 'allocation' -> 'adaptive' ->> 'num')::numeric as num,
         (s.specification -> 'allocation' -> 'adaptive' ->> 'den')::numeric as den
) as floor
where e.study_id = $1
  and e.propensity_numerator is not null
  and (e.propensity_denominator <= 0
    or e.propensity_numerator <= 0
    or e.propensity_numerator >= e.propensity_denominator
    or (floor.num is not null
        and (floor.num * e.propensity_denominator > e.propensity_numerator * floor.den
             or e.propensity_numerator * floor.den
                > e.propensity_denominator * (floor.den - floor.num))))
order by e.ordinal;
