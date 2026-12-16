import RCompress.Formats.Zstd.Joint.LayoutCatalog

open RCompress Zstd Zstd.Joined.Stored.Compact.Layout

def main : IO Unit := do
  IO.println "w,regions,capacity,headroom,fits,power_two,efficient_fitting"
  let fitting := (List.range' 1 134).map (fun w => (groups w,total w))
  for w in [1:4097] do
    let n := total w
    let g := groups w
    let under := decide (n ≤ 2^40)
    unless under == (decide (w ≤ 134)) && n ≥ 1055327391012 do
      throw <| IO.userError "width"
    let pow := decide (2^w.log2 = w)
    let better := fitting.any (fun (a,b) => a ≤ g && b ≤ n && (a < g || b < n))
    if w ≤ 140 || pow then
      IO.println s!"{w},{g},{n},{2^40-n},{under},{pow},{under && !better}"
