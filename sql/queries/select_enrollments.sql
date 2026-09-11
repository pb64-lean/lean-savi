select ordinal, unit_id, ticket, selected, arm, propensity_numerator, propensity_denominator
from savi.enrollments
where study_id = $1
order by ordinal;
