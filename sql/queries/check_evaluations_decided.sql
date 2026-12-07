with study as (
  select s.*, t.prefix_length as terminal_length, t.decision as terminal_decision,
         array(select c ->> 'name' from jsonb_array_elements(s.specification -> 'conditions') as c
               order by (c ->> 'name') collate "C") as conditions
  from savi.studies as s
  left join savi.evaluations as t on t.study_id = s.id and t.id = s.terminal_evaluation
  where s.id = $1
)
select s.terminal_evaluation as id
from study as s
where s.terminal_evaluation is not null
  and (s.terminal_length is null or s.terminal_decision = 'continue')
union all
select e.id
from study as s
join savi.evaluations as e on e.study_id = s.id
cross join lateral (
  select (s.specification ->> 'minAdmitted')::numeric as min_admitted,
         (s.specification ->> 'maxAdmitted')::numeric as max_admitted,
         (s.specification -> 'alpha' ->> 'num')::numeric as alpha_num,
         (s.specification -> 'alpha' ->> 'den')::numeric as alpha_den
) as p
cross join lateral (
  select array(select v.condition from savi.verdicts as v where v.evaluation_id = e.id
               order by v.condition collate "C") as names,
         array(select v.condition from savi.verdicts as v where v.evaluation_id = e.id and not v.holds
               order by v.condition collate "C") as failing
) as verdicts
where verdicts.names collate "C" <> s.conditions
   or ((s.terminal_evaluation is null or e.prefix_length <= s.terminal_length)
       and (e.decision <> (case
              when p.min_admitted <= e.prefix_length
                   and p.alpha_den * e.evidence_denominator <= e.evidence_numerator * p.alpha_num
                then case when cardinality(verdicts.failing) = 0 then 'reject_null' else 'vetoed' end
              when p.max_admitted <= e.prefix_length then 'exhausted'
              else 'continue'
            end)::savi.decision
         -- The loader reconstructs another vetoed row's decision with the terminal failing names.
         or (e.decision = 'vetoed' and e.id <> s.terminal_evaluation
             and verdicts.failing collate "C" <> array(
               select v.condition from savi.verdicts as v
               where v.evaluation_id = s.terminal_evaluation and not v.holds
               order by v.condition collate "C"))));
