import RCompress.Algorithms.Waves.ShortcutEquivalence

open RCompress RCompress.LZ LZ.Wave

namespace WEquivStudy

def tokens (seed n : Nat) := (List.range n).flatMap fun i =>
  [Token.lit (UInt8.ofNat i),.copy ((i*7919+seed)%16+1) (3+(i*i+seed*11)%44),
   .copy (seed%6+1) (4+seed%9)]

def check (w cap n : Nat) : IO Unit := do
  let p := Limits.mk 64 3 258
  let h := (List.range 16).map UInt8.ofNat
  let fee : Fee := fun m => 2+3*m.stages
  let ms := Profile.menu w
  let mut old := 0
  let mut hidden := 0
  let mut saved := 0
  let mut gain := 0
  let mut cost := 0
  for i in [:16] do
    let ts := tokens i n
    let xs := program ts
    let ys := Shortcut.program cap ts
    let some value := decode p h ts | throw <| IO.userError "input"
    let some original := Local.plan ms fee xs | throw <| IO.userError "normal"
    let some fresh := Local.plan ms fee ys | throw <| IO.userError "candidate"
    unless fresh.cost ≤ original.cost && perform ms h ys original.tasks == some value &&
        Shortcut.replay ms fee p h value.length cap ts == some value &&
        (Shortcut.replay ms fee p h (value.length-1) cap ts).isNone do
      throw <| IO.userError "schedules"
    if fresh.cost < original.cost then saved := saved+1
    gain := max gain (original.cost-fresh.cost)
    old := old+original.cost
    cost := cost+fresh.cost
    hidden := hidden+(xs.zip ys).countP (fun pair => pair.1 != pair.2)
  IO.println s!"{2^w},{cap},{n},{old},{cost},{saved},{gain},{hidden}"

end WEquivStudy

def main : IO Unit := do
  IO.println "width,cap,groups,original,shortened,strict,max_gain,changed_lanes"
  for w in [2,3,4,5] do
    for cap in [0,1,2,4,7,8,15,16,31,32,64] do
      for n in [1,4,11] do WEquivStudy.check w cap n
