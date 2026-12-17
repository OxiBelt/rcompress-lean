import RCompress.Formats.Brotli.Snapshots.SupportFailure

namespace Experiments.MKRejectStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  IO.println "masks,requests,largestFailOrZero,checkedBudgets,rejected"
  for k in [:65] do
    let base := (List.range k).map UInt64.ofNat
    let xs := (List.replicate 4 (base ++ base.reverse)).flatten
    let mut missed := 0
    for c in [:67] do
      let got := Palette.limited c xs
      let reverse := Palette.limited c xs.reverse
      unless got.isSome == (k ≤ c) && got.isSome == reverse.isSome do
        throw <| IO.userError "cap"
      if got.isNone then missed := missed+1
    IO.println s!"{k},{xs.length},{if k == 0 then 0 else k-1},67,{missed}"

end Experiments.MKRejectStudy
