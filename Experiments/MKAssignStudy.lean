import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Brotli.Segmentation.SnapshotGap
import RCompress.Formats.Brotli.Snapshots.LayoutPrices
import RCompress.Formats.Brotli.Snapshots.FullFootprint
import RCompress.Formats.Brotli.Snapshots.PooledSources

namespace Experiments.MKAssignStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli.Snapshots.Palette.Pool

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let l : Masks.Library := ⟨s,#[Tile.Bank.Gap.words],#[Search.Length.Saturated.bank.expand]⟩
  IO.println "count,mode,positions,required,stored,queries"
  for n in [0,1,4,16,64] do
    let bs := (List.range n).map fun i => Binding.mk (UInt8.ofNat (i%2)) (UInt8.ofNat (i/2%2))
    let policy : Masks.Policy := fun i _ => (i*i+3*i+1)%16
    let needs := requests l policy bs
    for (method,j) in Palette.forms.zipIdx do
      let f := Palette.guarded .flat 8 (fun _ => method)
      let ps := Palette.Pool.install f l needs bs
      unless ps.map Palette.Source.dict == bs.map l.dict do throw <| IO.userError "alignment"
      let mut required := 0
      let mut stored := 0
      let mut count := 0
      for ((p,b),i) in (ps.zip bs).zipIdx do
        for len in [4,6,12,24,31] do
          let pop := population p.dict.words.depths len
          for index in [:min 16 pop] do
            let xs := p.dict.words.fetch len index
            let value := Palette.resolve p.rows len index xs.length
            if index < policy i b then
              unless value == some (Palette.image xs) do throw <| IO.userError "coverage"
              required := required+1
            if value.isSome then stored := stored+1
            unless Palette.fetch p len index == p.dict.get len index do throw <| IO.userError "bytes"
            count := count+1
      IO.println s!"{n},{j},{ps.length},{required},{stored},{count}"

end Experiments.MKAssignStudy
