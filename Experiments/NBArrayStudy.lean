import RCompress.Formats.Zlib.Preset.DecisionArray

namespace Experiments.NBArrayStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "pairs,words,bytes,checks,queries,last,spare"
  for n in (List.range 38)++[63,64,65,127,128,129,255,256,257,1024,4096,32768] do
    let codes := (Array.range n).map fun i => Signature.digit (i*i+97*i+n)
    let table := Signature.build codes
    for i in [:n+12] do
      let got := table.get i
      unless got == codes[i]? do throw <| IO.userError "address"
      if let some c := got then
        for x in List.finRange 11 do
          let q := Signature.query x
          unless lookupCode c q == decide (x.val ≤ c.val) do throw <| IO.userError "answer"
    let last := (table.rows.back?).map UInt32.toNat
    IO.println s!"{n},{table.rows.size},{table.rows.size*4},{n+12},{n*11},{last.getD 0},{9*table.rows.size-n}"

end Experiments.NBArrayStudy
