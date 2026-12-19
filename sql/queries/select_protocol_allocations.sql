select a.study_id, a.ordinal, a.unit_id, a.source_idx, a.allocation_prefix, a.delivery_count,
  o.data
from savi.protocol_allocations as a
join savi.protocol_offers as o on o.source_idx = a.source_idx
order by a.study_id, a.ordinal;
