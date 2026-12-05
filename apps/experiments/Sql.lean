/-! Fixed SQL for the application-owned catalog. Values are bound as parameters. -/

namespace Experiments.Sql

def migration : String := "
create schema if not exists savi_experiments;
create table if not exists savi_experiments.catalog (
  name text primary key,
  study_id uuid not null unique references savi.studies(id),
  metric_name text not null,
  baseline jsonb not null check (jsonb_typeof(baseline) = 'object'),
  candidate jsonb not null check (jsonb_typeof(candidate) = 'object')
);"

def lockName : String :=
  "select pg_advisory_xact_lock(hashtextextended($1::text, 0))::text"

def byName : String := "
select jsonb_build_object('id', study_id::text, 'name', name, 'metricName', metric_name,
  'baseline', baseline, 'candidate', candidate)::text
from savi_experiments.catalog where name = $1::text"

def byId : String := "
select jsonb_build_object('id', study_id::text, 'name', name, 'metricName', metric_name,
  'baseline', baseline, 'candidate', candidate)::text
from savi_experiments.catalog where study_id::text = $1::text"

def insert : String := "
insert into savi_experiments.catalog (name, study_id, metric_name, baseline, candidate)
values ($1::text, $2::uuid, $3::text, $4::jsonb, $5::jsonb) returning name"

end Experiments.Sql
