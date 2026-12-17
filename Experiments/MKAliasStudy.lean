import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Segmentation.SnapshotGap
import RCompress.Formats.Brotli.Snapshots.LayoutPrices
import RCompress.Formats.Brotli.Snapshots.FullFootprint
import RCompress.Formats.Brotli.Snapshots.PooledRows

namespace Experiments.MKAliasStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli.Snapshots.Palette.Pool

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "custom,layout,requested,keys,banks,bytes,queries"
  for n in [0,1,3,31,64] do
    let l : Masks.Library := ⟨s,Array.replicate n Tile.Bank.Gap.words,#[]⟩
    let demands : List Need := [⟨0,2⟩,⟨n,5⟩,⟨2,8⟩,⟨n,9⟩,⟨255,255⟩]
    for (method,j) in Palette.forms.zipIdx do
      let f := Palette.guarded .compact 16 (fun _ => method)
      let p := Palette.Pool.allocate f l demands
      let mut bytes := 0
      let mut count := 0
      let mut used := 0
      for (row,i) in p.zipIdx do
        let word := l.fetch i
        let k := demand demands i
        if k > 0 then used := used+1
        bytes := bytes+(row.foldl (fun a x => a+x.payload) 0)
        for size in [4,7,24,31] do
          for index in [0,2,8,9] do
            let xs := word.fetch size index
            let ans := Palette.resolve row size index xs.length
            let want := if index < min k (population word.depths size) then
                some (Palette.image xs) else none
            unless ans == want do throw <| IO.userError "access"
            count := count+1
      IO.println s!"{n},{j},{demands.length},{used},{p.size},{bytes},{count}"

end Experiments.MKAliasStudy
