import RCompress.Formats.Brotli.Snapshots.Pages.UnitsCost

namespace Experiments.MLTotalCostStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "words,unit,mode,pages,width,old,new,headers,improves"
  for n in [0,1,8,16,255,256,512,2048,32767,32768] do
    for u in [1,2,4,8,16,32,128] do
      let p := 8*u
      for mode in [:3] do
        let xs := (List.range n).map fun i =>
          if mode == 0 then 0 else if mode == 1 then 15 else (i/p)%16
        let a := Ends.build u xs
        let old := Page.price p xs
        let cnt := Page.amount p n
        unless a.bytes == Ends.cost u xs && a.index.stride ≤ 15 &&
            a.bytes+cnt ≤ old && a.index.bytes.size ≤ 2*cnt do throw <| IO.userError "charge"
        let saving := decide (a.bytes < Page.charge xs)
        unless saving == (8*a.index.bytes.size+Page.fillTotal p xs <
            Page.saved p xs+Page.fill xs) do throw <| IO.userError "threshold"
        IO.println s!"{n},{u},{mode},{cnt},{a.index.stride},{old},{a.bytes},{a.index.bytes.size},{saving}"

end Experiments.MLTotalCostStudy
