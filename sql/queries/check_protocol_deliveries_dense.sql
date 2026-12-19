select d.seq
from (
  select seq, row_number() over (order by seq) - 1 as expected
  from savi.protocol_deliveries
) as d
where d.seq <> d.expected
order by d.seq;
