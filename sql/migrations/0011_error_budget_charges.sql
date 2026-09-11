-- error_budget_charges: each study charges its account exactly once.
-- `error_budget_charges_study_id_key` is one charge per study
-- (`Store.Invariant.chargesDistinct`, `expected_falseRejections_le`);
-- `error_budget_charges_account_id_fkey` is that every charge names an
-- account (`Store.Invariant.chargesAccounts`, the refusal `unknownAccount`);
-- `error_budget_charges_study_id_fkey` is that every charge names a
-- registered study (`Store.Invariant.chargesRegistered`). That the charges
-- stay within the bound is the refusal `budgetExceeded`. The positive
-- denominator is the trigger `error_budget_charges_positive_denominator`
-- (0012).
create table savi.error_budget_charges (
  account_id        text not null,
  study_id          uuid not null,
  alpha_numerator   numeric not null,
  alpha_denominator numeric not null,
  constraint error_budget_charges_pkey primary key (account_id, study_id),
  constraint error_budget_charges_study_id_key unique (study_id),
  constraint error_budget_charges_account_id_fkey foreign key (account_id)
    references savi.error_budgets (id),
  constraint error_budget_charges_study_id_fkey foreign key (study_id) references savi.studies (id)
);
