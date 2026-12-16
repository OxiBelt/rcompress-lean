import RCompress.Algorithms.Waves.MaskLadder

open RCompress.LZ.Wave.Local.Skip

def main : IO Unit := do
  IO.println "width,mask,levels,repeated_shifts,shared_shifts,data_bytes"
  for w in [1,2,3,8,16,31,32,33,64,65,128,258] do
    for (p,id) in [0,1,2^(w-1),2^w-1,(2^w-1)/7].zipIdx do
      let n := w.log2+1
      let xs := ladder p n
      let want := ((List.range n).map (fun i => Level.mk (2^i) (cover p (2^i)))).reverse
      unless xs == want && xs.all (fun x => x.fields < 2^w) do throw <| IO.userError "level"
      let shifts := (xs.map fun x => x.span-1).sum
      IO.println s!"{w},{id},{n},{shifts},{n-1},{n*((w+7)/8)}"
