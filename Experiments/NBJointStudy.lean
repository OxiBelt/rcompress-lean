import RCompress.Formats.Zlib.Preset.JointMinimum

namespace Experiments.NBJointStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "entries,shift,states,word,reads,bits,roundedNibbles"
  let examples := (List.finRange 11).map examplePair
  for n in [0,1,2,3,4,5,8,9,10,16,18,19] do
    for shift in [0,5,10] do
      let ps := (List.range n).map fun i => examples[(i+shift)%11]?.getD ([],[])
      let w := compactTable ps
      let codes := Signature.classes ps
      unless w < 11^n && unpackList n w == codes do throw <| IO.userError "index"
      for (value,i) in codes.zipIdx do
        for t in List.finRange 11 do
          let q := Signature.query t
          unless Signature.answer w i q == lookupCode value q do throw <| IO.userError "lookup"
      let bits := if n == 0 then 0 else (11^n-1).log2+1
      IO.println s!"{n},{shift},{11^n},{w},{11*n},{bits},{(n+1)/2}"

end Experiments.NBJointStudy
