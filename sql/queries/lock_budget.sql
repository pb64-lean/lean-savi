select id
from savi.error_budgets
where id = $1
for update;
