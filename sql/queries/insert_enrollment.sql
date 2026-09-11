insert into savi.enrollments (study_id, ordinal, unit_id, ticket, selected, arm,
  propensity_numerator, propensity_denominator)
values ($1, $2, $3, $4, $5, $6, $7, $8);
