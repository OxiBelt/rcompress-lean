import RCompress.Formats.Zstd.Joint.PendingIndex

open RCompress LZ Zstd Zstd.Joined Pending Pending.Bands

namespace ZIndexStudy

def fixtures : List (Ledger × Ledger) :=
  let x := machine.record first
  let y := machine.record second
  let a (n : Nat) : Ledger := ⟨.pending 0 1 n false,[],100⟩
  let b (n : Nat) : Ledger := ⟨.pending 1 0 n true,[],110⟩
  [(x,y),(y,x),(x,x),(machine.record [],machine.record [.lit 1]),
    (a 0,a 1),(a 1,b 2),(a 16,b 0),(a 32768,b 0),(a 131071,b 131072)]

end ZIndexStudy

def main : IO Unit := do
  IO.println "prefix,pairs,full_slots,index_slots,unique_slots,worst_slots,accept,zero_misses"
  for i in [0,1,7,11,12,16,31,127,256,511,4096,65535,131072] do
    let mut indexed := 0
    let mut unique := 0
    let mut cap := 0
    let mut yes := 0
    let mut stale := 0
    for (x,y) in ZIndexStudy.fixtures do
      let pts := points i x.state y.state
      let correct := Pending.test i x y
      unless check i x y == correct && pts.length ≤ 73 do throw <| IO.userError "mismatch"
      if correct then yes := yes+1
      if compareAt x y 0 && !correct then stale := stale+1
      cap := max cap pts.length
      indexed := indexed + pts.length
      unique := unique + pts.eraseDups.length
    let k := ZIndexStudy.fixtures.length
    IO.println s!"{i},{k},{k*(i+1)},{indexed},{unique},{cap},{yes},{stale}"
