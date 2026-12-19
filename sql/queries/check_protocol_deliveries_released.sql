select d.seq
from savi.protocol_deliveries as d
where not exists (select 1 from savi.protocol_releases as r where r.unit_id = d.unit_id)
order by d.seq;
