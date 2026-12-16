import RCompress.Algorithms.Waves.ProbeMinimum

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "n,header,edge,inputs,total_certificates,oracle_cost"
  for n in [:8] do
    let words := List.range (2^(n+1))
    let sets := words.map (visible n)
    for (h,a) in [(0,0),(0,1),(1,0),(1,1),(3,2),(7,1),(12,1)] do
      let mut total := 0
      let mut count := 0
      for bitsCode in words do
        let x := bits n bitsCode
        let ref := sets.filter (valid x)
        let expenses := ref.map (cost h a)
        let predicted := lower h a x
        let picked := oracle h a x
        unless valid x picked && cost h a picked == predicted &&
            expenses.min? == some predicted do throw <| IO.userError "minimum"
        count := count+ref.length
        total := total+predicted
      IO.println s!"{n},{h},{a},{words.length},{count},{total}"
