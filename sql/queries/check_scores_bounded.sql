select r.unit_id, r.arm
from savi.scores as r
join savi.studies as s on s.id = r.study_id
cross join lateral (
  select (s.specification -> 'bound' ->> 'num')::numeric as num,
         (s.specification -> 'bound' ->> 'den')::numeric as den
) as bound
where r.study_id = $1
  and (r.value_denominator <= 0
    or case
         when s.specification ->> 'design' = 'direct' then r.value_numerator < 0
         else r.value_numerator * bound.den < -(bound.num * r.value_denominator)
              or r.value_numerator * bound.den > bound.num * r.value_denominator
       end)
order by r.unit_id, r.arm;
