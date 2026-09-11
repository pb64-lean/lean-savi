select e.id
from savi.evaluations as e
join savi.studies as s on s.id = e.study_id
where e.study_id = $1
  and exists (
    select 1
    from savi.evaluations as t
    where t.study_id = e.study_id
      and t.decision <> 'continue'
      and t.prefix_length <= e.prefix_length
      and (t.decision <> e.decision
        or (t.decision = 'vetoed'
            and s.terminal_evaluation is null
            and (select coalesce(array_agg(v.condition order by v.condition collate "C"), array[]::text[])
                 from savi.verdicts as v where v.evaluation_id = t.id and not v.holds)
                <> (select coalesce(array_agg(v.condition order by v.condition collate "C"), array[]::text[])
                    from savi.verdicts as v where v.evaluation_id = e.id and not v.holds))))
order by e.prefix_length, e.evaluated_at, e.id;
