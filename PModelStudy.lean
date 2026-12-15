import RCompress.Algorithms.Waves.DirectLabels

open RCompress LZ LZ.Wave Joint

namespace PModelStudy

def inputs : Nat → List (List Token)
  | 0 => [[]]
  | n+1 => (inputs n).flatMap fun xs => [Token.lit 0::xs,Token.lit 1::xs]

def single : List Token → List (Encoding Bool Bool)
  | [] => [StateExample.tariff.empty]
  | t::ts =>
    let pool := (single ts).flatMap fun e =>
      (StateExample.tariff.offers t e.state).map (Tariff.prepend e)
    (pool.minOn? Encoding.bits).toList

def test (n : Nat) : IO Unit := do
  let g := StateExample.tariff
  let mut checked := 0
  let mut variants := 0
  let mut missed := 0
  let mut extra := 0
  for ts in inputs n do
    let full := g.all ts
    let some best := (full.filterMap g.close).min? | throw <| IO.userError "empty"
    let some naive := ((single ts).filterMap g.close).min? | throw <| IO.userError "single"
    unless full.all (fun e => e.tags.length == n) && best ≤ naive do throw <| IO.userError "codes"
    if best < naive then missed := missed+1
    extra := extra+naive-best
    checked := checked+1
    variants := variants+full.length
  IO.println s!"{n},{checked},{variants},{missed},{extra}"

end PModelStudy

def main : IO Unit := do
  IO.println "tokens,inputs,encodings,single_state_losses,excess_charge"
  for n in [:10] do PModelStudy.test n
