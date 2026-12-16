/-! The inventory runs at compile time in Axioms.lean, which imports the
server's root `main`. Keep the test entry point separate from the server. -/

def main : IO UInt32 := do
  IO.println "PASS: axiom check of the experiment application"
  return 0
