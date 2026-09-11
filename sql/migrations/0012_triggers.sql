-- The rules of specification section 5 that the generator does not model as
-- check constraints, enforced by row triggers instead: positive
-- denominators (`check (x_denominator > 0)`; the generator models no numeric
-- comparison), the coupling of arm and propensity in enrollments (`check
-- ((arm is null) = (propensity_numerator is null))`; the generator models no
-- Boolean equality of null tests), and the write discipline of the schema
-- (rows are appended and never updated, except the study status, which
-- moves forward once). PostgreSQL enforces each rule on every insert and
-- update whatever client writes the row.

-- A denominator is positive and finite; every `*_denominator` column of the
-- schema stores the denominator of an exact rational. `NaN` and `Infinity`
-- are refused as well: the specification's `check (x_denominator > 0)`
-- admits both, since PostgreSQL orders them above every number, and
-- neither is the denominator of a rational.
create function savi.require_positive(value numeric, column_name text) returns void
language plpgsql immutable as $$
begin
  if value <= 0 or value = 'NaN'::numeric or value = 'Infinity'::numeric then
    raise exception '% must be positive, got %', column_name, value
      using errcode = 'check_violation';
  end if;
end;
$$;

-- One trigger function for every denominator column: the column is named
-- by the trigger's argument and read through the row's jsonb form, which
-- carries numeric values exactly.
create function savi.positive_denominator() returns trigger
language plpgsql as $$
begin
  perform savi.require_positive((to_jsonb(new) ->> tg_argv[0])::numeric, tg_argv[0]);
  return new;
end;
$$;

-- scores.value_denominator > 0: the stored value is an exact rational
-- (`betFactor_nonneg` on stored `direct` rows reads it).
create trigger scores_positive_denominator
  before insert or update on savi.scores
  for each row execute function savi.positive_denominator('value_denominator');

-- evaluations.evidence_denominator > 0 (`evidence_append`, `anytime_typeI_le`).
create trigger evaluations_positive_denominator
  before insert or update on savi.evaluations
  for each row execute function savi.positive_denominator('evidence_denominator');

-- evaluation_components.wealth_denominator > 0 (`componentWealth_append`).
create trigger evaluation_components_positive_denominator
  before insert or update on savi.evaluation_components
  for each row execute function savi.positive_denominator('wealth_denominator');

-- error_budgets.bound_denominator > 0 (`expected_falseRejections_le`).
create trigger error_budgets_positive_denominator
  before insert or update on savi.error_budgets
  for each row execute function savi.positive_denominator('bound_denominator');

-- error_budget_charges.alpha_denominator > 0 (`expected_falseRejections_le`).
create trigger error_budget_charges_positive_denominator
  before insert or update on savi.error_budget_charges
  for each row execute function savi.positive_denominator('alpha_denominator');

-- enrollments: an arm is recorded exactly with a propensity, whose
-- numerator and denominator are recorded together and whose denominator is
-- positive (`Store.Invariant.armsWithPropensity`, `arms_from_tickets`,
-- `allocation_within_floor`).
create function savi.enrollments_arm_propensity() returns trigger
language plpgsql as $$
begin
  if (new.arm is null) <> (new.propensity_numerator is null)
     or (new.propensity_numerator is null) <> (new.propensity_denominator is null) then
    raise exception 'arm and propensity are recorded together'
      using errcode = 'check_violation';
  end if;
  if new.propensity_denominator is not null then
    perform savi.require_positive(new.propensity_denominator, 'propensity_denominator');
  end if;
  return new;
end;
$$;
create trigger enrollments_arm_propensity
  before insert or update on savi.enrollments
  for each row execute function savi.enrollments_arm_propensity();

-- Rows are appended and never updated: every table but `studies` refuses
-- updates (`enrollment_persists`, `acceptedPrefix_persists`, the fixed
-- valuation of every stored score, the evaluation log as the chain a
-- restart resumes from).
create function savi.append_only() returns trigger
language plpgsql as $$
begin
  raise exception 'rows of savi.% are appended and never updated', tg_table_name
    using errcode = 'integrity_constraint_violation';
end;
$$;
create trigger enrollments_append_only before update on savi.enrollments
  for each row execute function savi.append_only();
create trigger scores_append_only before update on savi.scores
  for each row execute function savi.append_only();
create trigger admissions_append_only before update on savi.admissions
  for each row execute function savi.append_only();
create trigger exclusions_append_only before update on savi.exclusions
  for each row execute function savi.append_only();
create trigger evaluations_append_only before update on savi.evaluations
  for each row execute function savi.append_only();
create trigger evaluation_components_append_only before update on savi.evaluation_components
  for each row execute function savi.append_only();
create trigger verdicts_append_only before update on savi.verdicts
  for each row execute function savi.append_only();
create trigger error_budgets_append_only before update on savi.error_budgets
  for each row execute function savi.append_only();
create trigger error_budget_charges_append_only before update on savi.error_budget_charges
  for each row execute function savi.append_only();

-- studies: a study is registered active without a terminal evaluation; its
-- identity, specification, digests and registration time never change; and
-- its status moves from `active` to `terminal` once, together with the
-- terminal evaluation (`specification_immutable`, `terminal_set_once`,
-- `Store.Invariant.statusTerminal`, `evaluation_binds_spec`,
-- `terminal_absorbing`).
create function savi.studies_forward_once() returns trigger
language plpgsql as $$
begin
  if tg_op = 'INSERT' then
    if new.status <> 'active' or new.terminal_evaluation is not null then
      raise exception 'a study is registered active without a terminal evaluation'
        using errcode = 'check_violation';
    end if;
    return new;
  end if;
  if new.id <> old.id
     or new.specification <> old.specification
     or new.specification_digest <> old.specification_digest
     or new.score_digest <> old.score_digest
     or new.registered_at <> old.registered_at then
    raise exception 'the specification of a study is never updated'
      using errcode = 'integrity_constraint_violation';
  end if;
  if old.status <> 'active' or old.terminal_evaluation is not null
     or new.status <> 'terminal' or new.terminal_evaluation is null then
    raise exception 'the status of a study moves from active to terminal once'
      using errcode = 'integrity_constraint_violation';
  end if;
  return new;
end;
$$;
create trigger studies_forward_once
  before insert or update on savi.studies
  for each row execute function savi.studies_forward_once();
