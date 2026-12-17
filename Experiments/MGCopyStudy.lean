import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Segmentation.ReadbackArrays

namespace Experiments.MGCopyStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let extra : WordList := ⟨List.replicate 33 1,((List.range (33*32)).map UInt8.ofNat).toArray⟩
  let ds := [s.dict,{s.dict with words := extra}]
  IO.println "source,layout,limit,data,rows,slots,bytes,probes,defined"
  for (d,k) in ds.zipIdx do
    unless offset d.words.depths d.words.depths.length == d.words.data.size do
      throw <| IO.userError "data size"
    for (m,key) in [Tile.Layout.flat,.compact].zipIdx do
      for cap in [0,1,2,8,64,128,256,512,1024,2048,4096] do
        let p := Page.make m cap d
        let mut a := 0
        let mut b := 0
        let mut want := 0
        for n in [:35] do
          let pop := population d.words.depths n
          if 4 ≤ n && n ≤ 31 then want := want+min cap pop
          for i in [0,cap-1,cap,pop-1,9*pop,120*pop+1,d.capacity n-1,d.capacity n] do
            let answer := Page.get m p n i
            unless answer == d.get n i do throw <| IO.userError "row"
            a := a+1
            if answer.isSome then b := b+1
        unless p.slots == want && p.masks.size == 28 && want ≤ 28*cap &&
            4*want ≤ d.words.data.size do throw <| IO.userError "storage"
        IO.println s!"{k},{key},{cap},{d.words.data.size},{p.masks.size},{want},{8*want},{a},{b}"

end Experiments.MGCopyStudy
