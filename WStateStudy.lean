import RCompress.Algorithms.Waves.BoundaryEngine

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local
namespace WStateStudy

def run (r kind : Nat) : IO Unit := do
  let w := 2^r
  let d := Local.depth w
  let ms := Profile.menu r
  let xs := (List.range 73).map fun i =>
    match kind with
    | 0 => Op.back 1
    | 1 => if i%7 == 6 then Op.byte 33 else .back 2
    | 2 => Op.back (i%16+1)
    | _ => if i%5 == 2 then Op.back 0 else .back (i+99)
  let valid := (execute (List.replicate 16 7) xs).isSome
  unless valid == (kind < 3) do throw <| IO.userError "input"
  let mut q := Local.start w d ms
  let mut compared := 0
  for (x,i) in xs.zipIdx do
    q := Local.step q x
    unless q.seen ≤ w-1 && q.bank.slots == Code.slots w d && q.bank.payload == Code.payload w d &&
        q.sizes.map Prod.fst == ms && q.sizes.all (fun a => a.2 ≤ a.1.width) do
      throw <| IO.userError "bounded"
    if valid then
      unless q.sizes == windows ms xs (i+1) do throw <| IO.userError "width"
      compared := compared+ms.length
  for i in [:xs.length+1] do
    let p := Local.packets w d ms [[],xs.take i,[],xs.drop i,[]]
    unless p.sizes == q.sizes && p.seen == q.seen do throw <| IO.userError "packets"
  IO.println s!"{r},{w},{d},{kind},{valid},{compared},{xs.length+1},{q.bank.slots},{q.bank.payload}"

end WStateStudy

def main : IO Unit := do
  IO.println "r,width,stored_depth,pattern,valid,endpoint_comparisons,splits,entries,payload_bits"
  for r in [:7] do
    for kind in [:4] do WStateStudy.run r kind
