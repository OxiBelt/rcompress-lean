import RCompress.Algorithms.Waves.CompactRings

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local

namespace WBankStudy

def input (len seed : Nat) :=
  (List.range len).map fun i =>
    match seed with
    | 0 => Op.back 1
    | 1 => Op.back (i%31+1)
    | 2 => if i%9 == 0 then .byte 1 else .back 3
    | _ => .back (((i+seed)*7349+i*i*31)%32+1)

def run (w d seed : Nat) : IO Unit := do
  let xs := input (w*4+121) seed
  let some _ := execute (List.replicate 32 7) xs | throw <| IO.userError "input"
  let absolute := (List.range (d+1)).map fun j =>
    ((power (compile xs) j).map Cell.address).toArray
  let mut recent := Bank.init w 0 d
  let mut tests := 0
  for (x,i) in xs.zipIdx do
    let (vs,more) := Bank.feed (raw w (min (w-1) i) x) recent
    unless vs.length == d+1 do throw <| IO.userError "levels"
    for (y,col) in vs.zip absolute do
      let some p := col[i]? | throw <| IO.userError "lookup"
      unless y == lag w (i+1) p do throw <| IO.userError "jump"
      tests := tests+1
    unless more.slots == Code.slots w d && more.payload == Code.payload w d do
      throw <| IO.userError "storage"
    recent := more
  IO.println s!"{w},{d},{seed},{xs.length},{tests},{recent.slots},{recent.payload}"

end WBankStudy

def main : IO Unit := do
  IO.println "width,levels,pattern,bytes,comparisons,cells,logical_bits"
  for w in [0,1,2,3,5,8,13,16,31,32,64,127,128,256] do
    for d in [0,1,3,5,8] do
      for seed in [:4] do WBankStudy.run w d seed
