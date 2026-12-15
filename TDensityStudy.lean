import RCompress.Formats.Container.TileDensity

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  IO.println "stride,lower_rate_numerator,upper_rate_numerator,extents,exact_widths,max_excess,max_deficit"
  let sizes := List.range 260 ++ [512,1024,2048,4096,8192]
  let cases := sizes.map fun n =>
    let a := (roll base n).here
    (n, if a == 1 then 0 else (a-1).log2+1)
  for q in [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192] do
    let state := roll base q
    let lo := state.here.log2
    let hi := (state.three-1).log2+1
    let mut tight := 0
    let mut below := 0
    let mut above := 0
    for (n,w) in cases do
      let l := (lo*(n-3)+q-1)/q
      let h := (hi*n+q-1)/q
      unless l ≤ w && w ≤ h do throw <| IO.userError "density"
      if h == l then tight := tight+1
      below := max below (w-l)
      above := max above (h-w)
    IO.println s!"{q},{lo},{hi},{cases.length},{tight},{above},{below}"
