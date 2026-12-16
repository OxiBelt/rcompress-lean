import RCompress.Formats.Zstd.Templates.Schedule.BlockGrammar
import RCompress.Formats.Zstd.Templates.Schedule.Robust.DualPath

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def traceCost (s : State) (ms : List Mark) : List Job → Nat
  | [] => 0
  | j::js =>
    let (pick,remaining) := pull js.length ms
    let fee := match pick with
      | none => j.plain
      | some a => j.reuse+charge s a
    fee+traceCost (after s pick) remaining js

def main : IO Unit := do
  IO.println "length,endpoints,marked,rawAsymmetry,adjustedMismatches"
  let states : List State := [none,some 0,some 17,some 240]
  for n in [:10] do
    let js := (List.range n).map fun i => Job.mk (15+i) 9 [0,17,240]
    let mut count := 0
    let mut diff := 0
    for mask in [:2^n] do
      let ms := ((List.range n).reverse.filter (fun i => mask.testBit i)).map fun i =>
        Mark.mk i (if i%3 == 0 then 240 else if i%3 == 1 then 17 else 0)
      let reversed := mirror n ms
      for s in states do
        for t in states do
          let fwd := traceCost s ms js
          let bwd := traceCost t reversed js.reverse
          if fwd != bwd then diff := diff+1
          count := count+ms.length
          unless fwd+due (exitState s ms) t+credit s == bwd+due (exitState t reversed) s+credit t do
            throw <| IO.userError "duality"
    IO.println s!"{n},{16*2^n},{count},{diff},0"
