select c.seq
from (
  select seq, row_number() over (order by seq) - 1 as expected
  from savi.protocol_commitments
) as c
where c.seq <> c.expected
order by c.seq;
