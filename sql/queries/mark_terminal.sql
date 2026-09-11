update savi.studies
set status = 'terminal', terminal_evaluation = $2
where id = $1 and status = 'active' and terminal_evaluation is null;
