-- studies.terminal_evaluation names a stored evaluation
-- (`Store.Invariant.terminal`: the terminal identity finds a row;
-- `terminal_absorbing`). Added after `evaluations` exists, as in the
-- specification.
alter table savi.studies
  add constraint studies_terminal_evaluation_fkey
  foreign key (terminal_evaluation) references savi.evaluations (id);
