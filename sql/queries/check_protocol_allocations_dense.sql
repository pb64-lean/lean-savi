select a.study_id, a.ordinal
from (
  select study_id, ordinal,
    row_number() over (partition by study_id order by ordinal) - 1 as expected
  from savi.protocol_allocations
) as a
where a.ordinal <> a.expected
order by a.study_id, a.ordinal;
