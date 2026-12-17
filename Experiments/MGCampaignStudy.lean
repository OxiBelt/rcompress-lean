import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Brotli.Segmentation.TileCampaign

namespace Experiments.MGCampaignStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "shared,layout,limit,bytes,exact,rejectedTight,shortAccepted,flipAccepted,comparisons"
  for custom in [false,true] do
    let f := if custom then Shared.Search.Length.Saturated.file else Brotli.Singleton.emptyFile
    let d := if custom then Shared.Search.Length.Saturated.dict s else s.dict
    let ranks := if custom then [0,1,127,128,254] else [0,1,4,9,120]
    let src := f.compile s
    let baseline := Brotli.decode s.context src custom
    for (m,key) in [Tile.Layout.flat,.compact].zipIdx do
      for cap in [0,4,20,2048] do
        let p := Installed.make m cap src
        let mut exact := 0
        let mut tight := 0
        let mut short := 0
        let mut flip := 0
        let mut size := 0
        for n in [4:25] do
          let pop := population d.words.depths n
          for rank in ranks do
            for i in [0,3,4,pop-1] do
              let id := pop*rank+i
              let some out := d.get n id | throw <| IO.userError "lookup"
              let k := out.length
              if k == 0 then continue
              let wire := Brotli.Singleton.encode f n id k
              let changed := wire.modify (wire.length/2) (· ^^^ 1)
              for ((budget,target),tag) in [(k,wire),(k-1,wire),(k,wire.dropLast),(k,changed)].zipIdx do
                let ans := p.inflate s.context custom budget target
                unless ans == baseline budget target do throw <| IO.userError "cache mismatch"
                match tag with
                | 0 =>
                  unless ans == some out do throw <| IO.userError "word"
                  size := size+wire.length
                  exact := exact+1
                | 1 =>
                  if ans.isSome then throw <| IO.userError "budget"
                  tight := tight+1
                | 2 => if ans.isSome then short := short+1
                | _ => if ans.isSome then flip := flip+1
        IO.println s!"{custom},{key},{cap},{size},{exact},{tight},{short},{flip},{4*exact}"

end Experiments.MGCampaignStudy
