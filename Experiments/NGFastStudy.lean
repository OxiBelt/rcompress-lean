import RCompress.Algorithms.Checkpoint.Variable.TaggedBytes

namespace Experiments.NGFastStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "limit,lengths,payloads,tagged,clear,absentDistinct"
  for c in [0,1,2,3,7,8,16,32,63,64,128,256,512,4096,32768] do
    let sizes := ([0,1,2,c/2,c-1,c] : List Nat).eraseDups.filter (· ≤ c)
    let mut yes := 0
    let mut no := 0
    for n in sizes do
      for b in [0,1,2,127,255] do
        let xs := (List.range n).map (fun i => if i%3 == 0 then (0 : UInt8) else b)
        let z := Variable.mark c xs
        unless z.body.length == c && Variable.split z == some xs && z != absent c &&
            (Variable.split (absent c)).isNone do throw <| IO.userError "delimiter"
        if z.tagged then yes := yes+1 else no := no+1
    IO.println s!"{c},{sizes.length},{yes+no},{yes},{no},true"

end Experiments.NGFastStudy
