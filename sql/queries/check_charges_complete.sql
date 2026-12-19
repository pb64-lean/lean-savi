select s.id
from savi.studies as s
cross join lateral (
  select (s.specification -> 'alpha' ->> 'num')::numeric as num,
         (s.specification -> 'alpha' ->> 'den')::numeric as den
) as alpha
where s.id = $1
  and s.specification ->> 'budgetAccount' is not null
  and not exists (
    select 1
    from savi.error_budget_charges as c
    where c.study_id = s.id
      and c.account_id = s.specification ->> 'budgetAccount'
      and c.alpha_denominator > 0
      and c.alpha_numerator * alpha.den = alpha.num * c.alpha_denominator
  );
