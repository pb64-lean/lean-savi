select e.ordinal
from savi.enrollments as e
where e.study_id = $1
  and ((e.arm is null) <> (e.propensity_numerator is null)
    or (e.propensity_numerator is null) <> (e.propensity_denominator is null)
    or e.propensity_denominator <= 0
    or (e.arm = 'candidate')
       <> (e.ticket * e.propensity_denominator < e.propensity_numerator * 9007199254740992))
order by e.ordinal;
