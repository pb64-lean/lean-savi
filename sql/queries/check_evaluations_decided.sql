select e.id
from savi.evaluations as e
join savi.studies as s on s.id = e.study_id
cross join lateral (
  select (s.specification ->> 'minAdmitted')::numeric as min_admitted,
         (s.specification ->> 'maxAdmitted')::numeric as max_admitted,
         (s.specification -> 'alpha' ->> 'num')::numeric as alpha_num,
         (s.specification -> 'alpha' ->> 'den')::numeric as alpha_den
) as p
cross join lateral (
  select (p.min_admitted <= e.prefix_length
          and p.alpha_den * e.evidence_denominator <= e.evidence_numerator * p.alpha_num)
           as in_window,
         exists (select 1 from savi.verdicts as v
                 where v.evaluation_id = e.id and not v.holds) as failing
) as d
where e.study_id = $1
  and (s.terminal_evaluation is null or s.terminal_evaluation = e.id)
  and e.decision <> (case
                       when d.in_window and not d.failing then 'reject_null'
                       when d.in_window then 'vetoed'
                       when p.max_admitted <= e.prefix_length then 'exhausted'
                       else 'continue'
                     end)::savi.decision
order by e.prefix_length, e.evaluated_at, e.id;
