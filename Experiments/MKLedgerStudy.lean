import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.LayoutPrices
import RCompress.Formats.Brotli.Snapshots.PooledCharge

namespace Experiments.MKLedgerStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli.Snapshots.Palette.Pool

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let file := Masks.Repeated.file
  let l := Masks.Repeated.lib s
  IO.println "mode,limit,words,privateRaw,pooledRaw,payload,tableExtra,allBytes"
  for (method,j) in Palette.forms.zipIdx do
    for k in [0,1,4,8,16,32,64,256,1024,2048,4096] do
      let f := Palette.guarded .compact 16 (fun _ => method)
      let demands := requests l (fun _ _ => k) file.tables.map.pairs
      let p := Palette.Pool.allocate f l demands
      let charge := Palette.Pool.cost p
      let slots := Masks.footprint l demands
      let original := Masks.standalone l demands
      let extra := if method == .ranked then 2976 else 0
      unless charge ≤ 8*slots && charge ≤ 14336*k &&
          original == 64*slots do throw <| IO.userError "bound"
      IO.println s!"{j},{k},{slots},{8*original},{8*slots},{charge},{extra},{charge+extra}"

end Experiments.MKLedgerStudy
