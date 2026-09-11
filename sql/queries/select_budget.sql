select id, bound_numerator, bound_denominator
from savi.error_budgets
where id = $1;
