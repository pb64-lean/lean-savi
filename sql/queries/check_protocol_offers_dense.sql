select o.source_idx
from (
  select source_idx, row_number() over (order by source_idx) - 1 as expected
  from savi.protocol_offers
) as o
where o.source_idx <> o.expected
order by o.source_idx;
