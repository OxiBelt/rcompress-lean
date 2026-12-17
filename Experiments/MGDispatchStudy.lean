import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Brotli.Segmentation.PreparedEngines

namespace Experiments.MGDispatchStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let ds := [s.dict,Shared.Search.Length.Saturated.dict s]
  IO.println "source,layout,base,slots,limit,entries,probes,covered"
  for (d,k) in ds.zipIdx do
    for (layout,key) in [Tile.Layout.flat,.compact].zipIdx do
      for n in [4,6,12,24,31] do
        let pop := population d.words.depths n
        for cap in [0,1,8,pop/2,pop,pop+1] do
          let masks := Cached.seed layout cap d.words n
          let mut probes := 0
          let mut hit := 0
          for rank in [:d.transforms.size+1] do
            for i in [0,1,7,cap-1,cap,pop/2,pop-1] do
              let id := rank*pop+i
              let answer := d.get n id
              unless Cached.get layout d n masks id == answer do
                throw <| IO.userError "stored reference"
              probes := probes+1
              if answer.isSome && id%pop < masks.size then hit := hit+1
          unless masks.size == min cap pop do throw <| IO.userError "limit"
          IO.println s!"{k},{key},{n},{pop},{cap},{masks.size},{probes},{hit}"

end Experiments.MGDispatchStudy
