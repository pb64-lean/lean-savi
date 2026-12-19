select s.id
from savi.studies as s
where not exists (select 1 from savi.protocol_studies as p where p.study_id = s.id)
order by s.id;
