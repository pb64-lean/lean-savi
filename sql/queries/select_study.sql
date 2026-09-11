select id, specification, specification_digest, score_digest, status, terminal_evaluation
from savi.studies
where id = $1;
