select id
from savi.studies
where id = $1
for update;
