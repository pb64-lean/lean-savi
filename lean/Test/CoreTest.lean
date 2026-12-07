import Savi.Core.Basic
import Savi.Core.Bet
import Savi.Core.Evidence
import Savi.Core.Decide

/-!
Unit tests of the core mathematics on exact rationals: clipping, the betting
e-factor, the inverse-propensity-weighted score, the e-factor of every design,
component wealth, evidence over a two-component grid, component wealth and
evidence under stake rules that read the accepted prefix, and every decision
outcome. Every failure is printed and the process exits nonzero.
-/

open Savi

/-- Runs checks while accumulating the names of the failed ones. -/
abbrev Check := StateT (Array String) IO

/-- Records `name` as failed unless `ok`. -/
def check (name : String) (ok : Bool) : Check Unit :=
  unless ok do modify (·.push name)

/-- Records `name` as failed unless `actual` equals `expected`. -/
def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : Check Unit :=
  unless actual == expected do
    modify (·.push s!"{name}: expected {repr expected}, got {repr actual}")

/-- The all-zero digest. -/
def digest0 : Digest := ⟨ByteArray.mk (Array.replicate 32 0), rfl⟩

/-- A verdict on the condition `name` with the all-zero inputs digest. -/
def verdict (name : String) (holds : Bool) : Verdict := ⟨name, holds, digest0⟩

/-- A stake rule that halves the stake at every step: `1 / 2^(n + 1)` at
step `n`, the accepted prefix before the step having length `n`. -/
def halving (q : List Input) : Rat := 1 / 2 ^ (q.length + 1)

/-- A stake rule reading the last admitted unit: `1 / 4` after a scored unit
with a negative score, and `1 / 2` otherwise, including on the empty
prefix. -/
def afterLoss (q : List Input) : Rat :=
  match q.getLast? with
  | some (.scored d) => if d < 0 then 1 / 4 else 1 / 2
  | _ => 1 / 2

def tests : Check Unit := do
  -- Clipping.
  checkEq "clip inside" (clip 2 (1 / 2)) (1 / 2)
  checkEq "clip above" (clip 2 3) 2
  checkEq "clip below" (clip 2 (-3)) (-2)
  checkEq "clip zero bound" (clip 0 5) 0
  -- The betting e-factor.
  checkEq "betFactor gain" (betFactor 2 0 (1 / 2) 2) (3 / 2)
  checkEq "betFactor loss" (betFactor 2 0 (1 / 2) (-2)) (1 / 2)
  checkEq "betFactor clips" (betFactor 2 0 (1 / 2) 3) (3 / 2)
  checkEq "betFactor margin" (betFactor 2 1 1 2) (4 / 3)
  checkEq "betFactor floor" (betFactor 2 1 1 (-2)) 0
  checkEq "betFactor zero stake" (betFactor 2 1 0 (-2)) 1
  -- The inverse-propensity-weighted score.
  checkEq "ipwScore candidate" (ipwScore 2 .candidate (1 / 4) 1) 4
  checkEq "ipwScore baseline" (ipwScore 2 .baseline (1 / 4) 1) (-4 / 3)
  checkEq "ipwScore clips" (ipwScore 2 .candidate (1 / 4) 3) 8
  -- The e-factor of every design.
  checkEq "efactor direct" (efactor 2 0 (1 / 2) (.direct (7 / 3))) (7 / 3)
  checkEq "efactor scored" (efactor 2 0 (1 / 2) (.scored 2)) (3 / 2)
  checkEq "efactor paired" (efactor 2 0 (1 / 2) (.paired (-2))) (1 / 2)
  checkEq "efactor assigned candidate"
    (efactor 2 0 (1 / 2) (.assigned .candidate (1 / 4) 1)) (5 / 4)
  checkEq "efactor assigned baseline"
    (efactor 2 0 (1 / 2) (.assigned .baseline (1 / 4) 1)) (11 / 12)
  checkEq "efactor assigned range"
    (efactor 2 0 (1 / 2) (.assigned .candidate (3 / 4) 2)) (7 / 6)
  -- Component wealth.
  let pre : List Input := [.scored 2, .scored (-2), .direct 3]
  checkEq "componentWealth empty" (componentWealth 2 0 (1 / 2) []) 1
  checkEq "componentWealth prefix" (componentWealth 2 0 (1 / 2) pre) (9 / 4)
  checkEq "componentWealth append" (componentWealth 2 0 (1 / 2) (pre ++ [.scored 2])) (27 / 8)
  -- Evidence over a two-component grid.
  let grid : List Rat := [1 / 2, 1 / 4]
  checkEq "evidence empty prefix" (evidence 2 0 grid []) 1
  checkEq "evidence two components" (evidence 2 0 grid [.scored 2, .scored 2]) (61 / 32)
  checkEq "evidence append" (evidence 2 0 grid (pre ++ [.scored 2])) (441 / 128)
  -- Component wealth under a stake rule: the halving rule bets 1/2, 1/4, 1/8
  -- on the three units, with e-factors 3/2, 3/4 and 9/8; the rule reading
  -- the last unit bets 1/2, 1/2, 1/4, with e-factors 3/2, 1/2 and 5/4.
  let steps : List Input := [.scored 2, .scored (-2), .scored 2]
  checkEq "componentWealthWith empty" (componentWealthWith 2 0 halving []) 1
  checkEq "componentWealthWith halving one" (componentWealthWith 2 0 halving [.scored 2]) (3 / 2)
  checkEq "componentWealthWith halving" (componentWealthWith 2 0 halving steps) (81 / 64)
  checkEq "componentWealthWith halving append"
    (componentWealthWith 2 0 halving (steps ++ [.scored (-2)])) (1215 / 1024)
  checkEq "componentWealthWith after loss" (componentWealthWith 2 0 afterLoss steps) (15 / 16)
  checkEq "componentWealthWith after loss append"
    (componentWealthWith 2 0 afterLoss (steps ++ [.scored (-2)])) (15 / 32)
  checkEq "componentWealthWith constant rule"
    (componentWealthWith 2 0 (fun _ => 1 / 2) pre) (componentWealth 2 0 (1 / 2) pre)
  -- Evidence under stake rules.
  checkEq "evidenceWith empty prefix" (evidenceWith 2 0 [halving, afterLoss] []) 1
  checkEq "evidenceWith no rules" (evidenceWith 2 0 [] steps) 0
  checkEq "evidenceWith two rules" (evidenceWith 2 0 [halving, afterLoss] steps) (141 / 128)
  checkEq "evidenceWith append"
    (evidenceWith 2 0 [halving, afterLoss] (steps ++ [.scored (-2)])) (1695 / 2048)
  checkEq "evidenceWith constant rules"
    (evidenceWith 2 0 (grid.map fun stake => fun _ => stake) pre) (81 / 32)
  checkEq "evidenceWith constant rules is evidence"
    (evidenceWith 2 0 (grid.map fun stake => fun _ => stake) (pre ++ [.scored 2]))
    (evidence 2 0 grid (pre ++ [.scored 2]))
  -- Every decision outcome.
  let decideProp := @decide
  check "open Savi preserves the unqualified decide" (decideProp True)
  let ok := [verdict "c1" true, verdict "c2" true]
  let failing := [verdict "c1" true, verdict "c2" false, verdict "c3" false]
  checkEq "decide rejectNull" (Savi.decide 2 5 (1 / 10) 3 10 ok) .rejectNull
  checkEq "decide vetoed" (Savi.decide 2 5 (1 / 10) 3 10 failing) (.vetoed ["c2", "c3"])
  checkEq "decide continue below window" (Savi.decide 2 5 (1 / 10) 1 10 ok) .continue
  checkEq "decide continue below threshold" (Savi.decide 2 5 (1 / 10) 3 (99 / 10) ok) .continue
  checkEq "decide exhausted" (Savi.decide 2 5 (1 / 10) 5 1 ok) .exhausted
  checkEq "decide exhausted past maximum" (Savi.decide 2 5 (1 / 10) 6 1 ok) .exhausted
  checkEq "decide rejectNull at maximum" (Savi.decide 2 5 (1 / 10) 5 10 ok) .rejectNull
  checkEq "decide vetoed at maximum" (Savi.decide 2 5 (1 / 10) 5 10 failing)
    (.vetoed ["c2", "c3"])
  checkEq "decide rejectNull past maximum" (Savi.decide 2 5 (1 / 10) 6 10 ok) .rejectNull
  checkEq "decide vetoed past maximum" (Savi.decide 2 5 (1 / 10) 6 10 failing)
    (.vetoed ["c2", "c3"])
  -- Terminal decisions.
  check "continue not terminal" (!Decision.continue.isTerminal)
  check "rejectNull terminal" Decision.rejectNull.isTerminal
  check "vetoed terminal" (Decision.vetoed ["c2"]).isTerminal
  check "exhausted terminal" Decision.exhausted.isTerminal
  -- Tickets, digests and verdicts.
  checkEq "ticket space" Ticket.space 9007199254740992
  checkEq "ticket value" (Ticket.mk 5 (by decide)).value 5
  check "digest of 32 bytes" (Digest.ofByteArray? (ByteArray.mk (Array.replicate 32 1))).isSome
  check "digest of 31 bytes" (Digest.ofByteArray? (ByteArray.mk (Array.replicate 31 1))).isNone
  check "verdict equality" (verdict "c1" true == verdict "c1" true)
  check "verdict inequality" (verdict "c1" true != verdict "c1" false)

def main : IO UInt32 := do
  let ((), failures) ← tests.run #[]
  if failures.isEmpty then
    IO.println "core tests passed"
    return 0
  for failure in failures do
    IO.eprintln s!"FAIL {failure}"
  return 1
