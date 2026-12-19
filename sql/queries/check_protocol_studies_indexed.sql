select s.study_id
from savi.protocol_studies as s
where (select count(*) from savi.protocol_commitments as c where c.study_id = s.study_id)
   <> 1 + (select count(*) from savi.protocol_allocations as a where a.study_id = s.study_id)
order by s.study_id;
