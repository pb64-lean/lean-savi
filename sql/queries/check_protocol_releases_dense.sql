select r.seq
from (
  select seq, row_number() over (order by seq) - 1 as expected
  from savi.protocol_releases
) as r
where r.seq <> r.expected
order by r.seq;
