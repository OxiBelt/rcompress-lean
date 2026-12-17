import RCompress.Formats.Zlib.Preset.TokenEnvelope

namespace Experiments.NDReadyStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "window,credit,lists,feasible,impossible,peakIndices"
  let tokens := [Token.lit 65,Token.copy 0 3,Token.copy 1 0,Token.copy 1 2,
    Token.copy 1 3,Token.copy 3 3,Token.copy 4 258,Token.copy 4 259,
    Token.copy 16 7,Token.copy 32769 3]
  for w in [0,1,3,4,8,16,256,32768] do
    let initial := Tape.init w (List.replicate w 0)
    for k in [0,1,2,3,5,7,258,516] do
      let mut passed := 0
      let mut peak := 0
      for x in tokens do
        for y in tokens do
          let ts := [x,y]
          let t := Project.Task.mk ts []
          let r := Project.ready t w k
          unless r == (Tape.run Tape.splitEngine (Deflate.Fused.policy w) initial k ts).isOk do
            throw <| IO.userError "eligibility"
          if r then
            passed := passed+1
            peak := max peak (Project.positions t w).length
      unless peak ≤ min w k do throw <| IO.userError "workspace"
      IO.println s!"{w},{k},{tokens.length^2},{passed},{tokens.length^2-passed},{peak}"

end Experiments.NDReadyStudy
