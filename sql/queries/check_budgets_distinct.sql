select id
from savi.error_budgets
group by id
having count(*) > 1
order by id;
