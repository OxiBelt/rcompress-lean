import RCompress.Formats.Zlib.Preset.HistoryPlan

namespace Experiments.NDMarkStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "window,gap,commands,positions,initialCopiesBytes,visited,inserted,output"
  for info in [:8] do
    let w := 2^(8+info)
    let d := (List.range (w+17)).map fun j => UInt8.ofNat (137*j+13)
    let a := freeze d
    for gap in [3,5,17,65,257] do
      let first := (List.range (w/gap)).map fun j => Token.copy (w-j*(gap-3)) 3
      let xs := first ++ List.replicate (w/128+4) (Token.copy 3 258)
      let some out := Deflate.Live.expand Tape.splitEngine w (a.history w) (4*w+4096) xs |
        throw <| IO.userError "schedule"
      let t := Project.Task.mk xs (Wire.big 4 (Adler.digest out))
      let p := Project.positions t w
      let e := Credit.effort w xs 0
      unless p == Credit.indices xs && Project.pull p a == Project.key t (a.history w) &&
          e.1 ≤ min xs.length w && e.2 ≤ w do throw <| IO.userError "plan"
      IO.println s!"{w},{gap},{xs.length},{p.length},{first.length*3},{e.1},{e.2},{out.length}"

end Experiments.NDMarkStudy
