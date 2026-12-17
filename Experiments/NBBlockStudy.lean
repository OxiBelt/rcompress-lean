import RCompress.Formats.Zlib.Preset.DecisionDigits

namespace Experiments.NBBlockStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "codes,states,samples,checked,maximum,wordBits"
  for count in [0,1,2,3,4,5,8,9,10,17,18,19] do
    let maxVal := 11^count
    let total := min 20000 maxVal
    for j in [:total] do
      let v := if j+1 == total then maxVal-1 else
        if maxVal ≤ total then j else (j*11400714819323198485+j*j+3)%maxVal
      let book := unpackList count v
      unless book.length == count && digits book == v do throw <| IO.userError "inverse"
      for (digitValue,i) in book.zipIdx do
        unless digitValue == readAt v i do throw <| IO.userError "direct"
    let w := if maxVal == 1 then 0 else (maxVal-1).log2+1
    IO.println s!"{count},{maxVal},{total},{total*count},{maxVal-1},{w}"

end Experiments.NBBlockStudy
