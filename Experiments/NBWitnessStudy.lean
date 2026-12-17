import RCompress.Formats.Zlib.Preset.AllSignatures

namespace Experiments.NBWitnessStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "index,cutoff,left,right,idA,idB,tag,accept,fail,answers"
  for i in List.finRange 11 do
    let (d,e) := examplePair i
    let code := Signature.tag d e
    let mut yes := 0
    let mut answers := ""
    for j in List.finRange 11 do
      let q := Signature.query j
      let witness := Preset.separate q.head q.credit d e
      let possible := match witness with
        | none => false
        | some x => decide (x.length ≤ q.raw+8)
      let predicted := matchesQuery code q.head q.raw q.credit
      unless predicted != possible && predicted == decide (j.val ≤ i.val) do
        throw <| IO.userError "query row"
      if predicted then yes := yes+1
      answers := answers.push (if predicted then '1' else '0')
    IO.println s!"{i.val},{cutoff i},{d.length},{e.length},{Adler.digest d},{Adler.digest e},{code},{yes},{11-yes},{answers}"

end Experiments.NBWitnessStudy
