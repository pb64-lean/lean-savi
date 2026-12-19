select a.study_id, a.ordinal
from (
  select study_id, ordinal, unit_id, source_idx,
    lag(source_idx) over (partition by study_id order by ordinal) as previous
  from savi.protocol_allocations
) as a
join savi.protocol_studies as s on s.study_id = a.study_id
join savi.protocol_offers as o on o.source_idx = a.source_idx
where o.unit_id <> a.unit_id or a.source_idx < s.source_start
   or (a.previous is not null and a.previous >= a.source_idx)
order by a.study_id, a.ordinal;
