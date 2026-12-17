import RCompress.Formats.Brotli.Segmentation.SnapshotGap
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.SlotLedger

namespace Experiments.MHChargeStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w0 := Tile.Bank.Gap.words
  let w1 : WordList := ⟨[0,0,0,0,0,0,0,2,3],Array.replicate 92 127⟩
  let l : Masks.Library := ⟨s,#[w0,w1,w0,w1],#[]⟩
  IO.println "layout,needs,limit,declarations,peakCap,entries,bytes"
  for (m,key) in [Tile.Layout.flat,.compact].zipIdx do
    for n in [0,1,2,3,4,5,64] do
      for bound in [0,1,2,4,8,16,256,2048] do
        let xs := (List.range n).map fun i => Need.mk ((i*11+3)%5) (if i+1 == n then bound else (i*17+11)%(bound+1))
        let p := allocate m l xs
        let a := slots p
        let peak := (capacities l.count xs).foldl max 0
        unless a == footprint l xs && a ≤ 28*l.count*peak && peak ≤ bound do
          throw <| IO.userError "charge"
        IO.println s!"{key},{n},{bound},{p.size},{peak},{a},{8*a}"

end Experiments.MHChargeStudy
