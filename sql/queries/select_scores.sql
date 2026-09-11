select unit_id, arm, value_numerator, value_denominator, clipped
from savi.scores
where study_id = $1
order by unit_id collate "C", arm;
