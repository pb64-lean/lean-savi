-- studies.terminal_evaluation names a stored evaluation of the same study
-- (`Store.Invariant.terminal`: the terminal identity finds a row;
-- `terminal_absorbing`). Added after `evaluations` exists.
alter table savi.studies
  add constraint studies_terminal_evaluation_fkey
  foreign key (id, terminal_evaluation) references savi.evaluations (study_id, id);
