-- error_budgets: the accounts and their bounds, which exist before any
-- operation. `error_budgets_pkey` is the distinctness of accounts
-- (`Store.Invariant.budgetsDistinct`, checked by `budgetsDistinct`); a
-- nonnegative bound is checked by `budgetsNonneg`. The positive
-- denominator is the trigger `error_budgets_positive_denominator` (0012).
create table savi.error_budgets (
  id                text not null,
  bound_numerator   numeric not null,
  bound_denominator numeric not null,
  constraint error_budgets_pkey primary key (id)
);
