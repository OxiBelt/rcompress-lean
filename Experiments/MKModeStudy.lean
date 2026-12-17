import RCompress.Formats.Brotli.Snapshots.FallbackFamily

namespace Experiments.MKModeStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  IO.println "workload,size,length,unique,cap,form,spilled,bytes,queries"
  for (n,typ) in [0,4,11,24,31].zipIdx do
    for shape in [:3] do
      let ws := (List.range 128).map fun i =>
        let j := if shape == 0 then 0 else if shape == 1 then i%5 else i
        (List.range n).map fun k => UInt8.ofNat (j*131+k*(k*43+j*7))
      let seen := (ws.map Palette.image).eraseDups.length
      for cap in [0,1,4,16,seen-1,seen] do
        for (method,j) in [Palette.Form.raw,.ranked,.direct,.compact].zipIdx do
          let storage := Palette.prepare .flat cap method ws
          let spill := method != .raw && storage.form == .raw
          unless spill == ((method == .direct || method == .compact) && cap < seen) do
            throw <| IO.userError "choice"
          for (x,i) in ws.zipIdx do
            unless storage.load i n == some (Palette.image x) do throw <| IO.userError "lookup"
          unless (storage.load ws.length n).isNone do throw <| IO.userError "extent"
          IO.println s!"{3*typ+shape},{ws.length},{n},{seen},{cap},{j},{spill},{storage.bytes},{ws.length+1}"

end Experiments.MKModeStudy
