select e.ordinal
from savi.enrollments as e
join savi.studies as s on s.id = e.study_id
cross join lateral (
  select (s.specification -> 'allocation' -> 'adaptive' ->> 'num')::numeric as floor_num,
         (s.specification -> 'allocation' -> 'adaptive' ->> 'den')::numeric as floor_den,
         (s.specification -> 'allocation' -> 'fixed' ->> 'num')::numeric as fixed_num,
         (s.specification -> 'allocation' -> 'fixed' ->> 'den')::numeric as fixed_den
) as a
where e.study_id = $1
  and e.propensity_numerator is not null
  and (e.propensity_denominator <= 0
    or e.propensity_numerator <= 0
    or e.propensity_numerator >= e.propensity_denominator
    or (a.floor_num is not null
        and (a.floor_num * e.propensity_denominator > e.propensity_numerator * a.floor_den
             or e.propensity_numerator * a.floor_den
                > e.propensity_denominator * (a.floor_den - a.floor_num)))
    or (a.fixed_num is not null
        and e.propensity_numerator * 9007199254740992 <>
            e.propensity_denominator * greatest(1, least(9007199254740991,
              div(a.fixed_num * 9007199254740992 + a.fixed_den - 1, a.fixed_den)))))
order by e.ordinal;
