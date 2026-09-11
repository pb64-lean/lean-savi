select id
from savi.error_budgets
where bound_denominator <= 0 or bound_numerator < 0
order by id;
