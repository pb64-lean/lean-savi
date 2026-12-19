with ranked as (
  select c.seq, c.study_id, c.kind, c.source_start, c.allocation_ordinal,
    row_number() over (partition by c.study_id order by c.seq) - 1 as rank
  from savi.protocol_commitments as c
)
select r.seq
from ranked as r
join savi.protocol_studies as s on s.study_id = r.study_id
where (r.rank = 0 and (r.kind <> 'registration' or r.source_start is distinct from s.source_start))
   or (r.rank > 0 and (r.kind <> 'allocation' or r.allocation_ordinal is distinct from r.rank - 1))
order by r.seq;
