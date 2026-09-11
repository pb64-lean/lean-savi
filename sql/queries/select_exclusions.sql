select unit_id, rule
from savi.exclusions
where study_id = $1
order by unit_id collate "C";
