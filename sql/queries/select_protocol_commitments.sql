select c.seq, c.study_id, c.kind, c.source_start, c.allocation_ordinal,
  a.unit_id, a.source_idx, a.allocation_prefix, a.delivery_count, o.data
from savi.protocol_commitments as c
left join savi.protocol_allocations as a
  on a.study_id = c.study_id and a.ordinal = c.allocation_ordinal
left join savi.protocol_offers as o on o.source_idx = a.source_idx
order by c.seq;
