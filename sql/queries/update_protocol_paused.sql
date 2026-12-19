update savi.protocol_studies
set paused = $2
where study_id = $1;
