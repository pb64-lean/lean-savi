select e.ordinal
from savi.enrollments as e
where e.study_id = $1
  and e.propensity_numerator is not null
  and (e.propensity_denominator <= 0
    or mod(e.propensity_numerator * 9007199254740992, e.propensity_denominator) <> 0
    or (e.propensity_numerator * 9007199254740992) / e.propensity_denominator <= 0
    or (e.propensity_numerator * 9007199254740992) / e.propensity_denominator
       >= 9007199254740992)
order by e.ordinal;
