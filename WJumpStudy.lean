import RCompress.Algorithms.Waves.PointerDoubling

open RCompress RCompress.LZ LZ.Wave
namespace WJumpStudy

def pattern (n k : Nat) : List Op :=
  (List.range n).map fun i =>
    match k with
    | 0 => .back 1
    | 1 => .back 3
    | 2 => .back 17
    | 3 => if i%7 == 0 then .byte (UInt8.ofNat i) else .back 1
    | 4 => if i%11 == 1 then .byte 7 else .back (1+i/2)
    | _ => .back (1+(i*11939+3)%(32+i))

def run (k n : Nat) : IO Unit := do
  let h := (List.range 32).map (fun i => UInt8.ofNat (i+1))
  let xs := pattern n k
  let table := compile xs
  let some out := execute h xs | throw <| IO.userError "input"
  let mut best := 20
  let mut hops := 0
  let mut initial := 0
  let mut last := 0
  for r in [:9] do
    let t := power table r
    let openCount := t.countP (fun a => !ready a)
    if r == 0 then initial := openCount
    if r == 8 then last := openCount
    for (c,i) in t.zipIdx do
      unless c == walk table (2^r) (.lane i) && c.read h out == out[i]? do
        throw <| IO.userError "substitution"
    let val := materialize h xs r
    unless val == (if openCount == 0 then some out else none) do throw <| IO.userError "gather"
    if openCount == 0 then best := min best r
    if best == 20 then hops := hops+openCount
  unless best ≤ 8 && last == 0 do throw <| IO.userError "termination"
  IO.println s!"{k},{n},{initial},{best},{hops},{best*n}"

end WJumpStudy

def main : IO Unit := do
  IO.println "mode,width,internal,first_ready,active_hops,dense_lane_updates"
  for k in [:6] do
    for n in [0,1,2,3,4,7,8,9,15,16,17,31,32,33,64,127,128,129,256] do WJumpStudy.run k n
