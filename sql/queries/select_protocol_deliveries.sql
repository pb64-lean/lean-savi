select seq, study_id, unit_id, arm, outcome
from savi.protocol_deliveries
order by seq;
