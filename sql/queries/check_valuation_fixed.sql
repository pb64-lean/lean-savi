select s.id
from savi.studies as s
where s.id = $1
  and encode(s.score_digest, 'hex') <> lower(s.specification ->> 'scoreDigest');
