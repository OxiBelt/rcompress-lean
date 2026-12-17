import RCompress.Formats.Shared.Search.Share.SoleReentry

namespace Experiments.LZReturnStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  let rows := (List.range' 1 6).flatMap fun t =>
    (List.range 13).map fun q => RowLoad.mk t q
  IO.println "population,pairs,sampledVolumes,openedAtOne,offAtTwo,reentry,strictReturn"
  for w in [1,2,3,4,8,16,32] do
    let mut first := 0
    let mut off := 0
    let mut gaps := 0
    let mut losses := 0
    for a in rows do
      for b in rows do
        let xs := [a,b]
        let activated := (List.range' 1 16).map fun k => decide (demanded w xs k)
        if activated.headD false then first := first+1
        if !activated[1]! then off := off+1
        let mut left := false
        let mut paused := false
        for (on,k) in activated.zipIdx do
          if on then
            if paused then
              gaps := gaps+1
              if surplus w xs k < w then losses := losses+1
              unless w == 2 && k == 2 && surplus w xs 2 == w && xs.contains ⟨1,1⟩ do
                throw <| IO.userError "gap"
            paused := false
            left := true
          else if left then paused := true
    IO.println s!"{w},{rows.length^2},16,{first},{off},{gaps},{losses}"

end Experiments.LZReturnStudy
