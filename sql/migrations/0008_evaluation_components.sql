-- evaluation_components: one wealth per stake component of an evaluation.
-- `evaluation_components_pkey` is one wealth per component
-- (`componentWealth_append`); `evaluation_components_evaluation_id_fkey` is
-- that every component belongs to a stored evaluation;
-- `evaluation_components_component_check` is the index's domain. The
-- positive denominator is the trigger
-- `evaluation_components_positive_denominator` (0012).
create table savi.evaluation_components (
  evaluation_id      uuid not null,
  component          integer not null,           -- index into the stake policy's components
  wealth_numerator   numeric not null,
  wealth_denominator numeric not null,
  constraint evaluation_components_pkey primary key (evaluation_id, component),
  constraint evaluation_components_evaluation_id_fkey foreign key (evaluation_id)
    references savi.evaluations (id),
  constraint evaluation_components_component_check check (component >= 0)
);
