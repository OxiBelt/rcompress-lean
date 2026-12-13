import Checks.Common

namespace Checks
open RCompress LZ Deflate Deflate.Split

def sharedSuffix : IO Unit := do
  let mut paths := 0
  for xs in Experiments.boundedWords 6 do
    let data := ([7,0,0,1,1]++xs).toArray
    for (slots,d) in [(1,3),(11,4)] do
      let x := Split.index data slots d
      for n in [:data.size+1] do
        let t := x.primary.slice 0 n
        verify "range capacity" (t.size == n+1)
        for i in [:n+1] do
          let path := Bellman.suffix t 0 n i
          let h := Split.Shared.history data i
          let s := segment data i n
          let original := Shortest.tokens (Shortest.fast h s slots d)
          verify "same clipped edge order" (path == original && LZ.decode limits h path == some s)
          paths := paths+1
  let policies : List Reprice.Policy := [.explore 8,.strict,.strict]
  let preset := (List.range 32773).map (fun i => UInt8.ofNat (i*17+i/7))
  for h in [[],[9,0,1,0,0,0],preset] do
    for xs in [[],[0,1,0,1,0,0,0,0,0],preset.drop 5 |>.take 22] do
      let depth := if h.length > 100 then 5 else 16
      let builder := learned 16 depth policies
      let orig := Split.compress builder 9 2 h xs
      let reuse := Split.Shared.compress 16 depth 9 2 policies h xs
      verify "match after trimming" (reuse == orig)
      let z := Split.Shared.zlib 16 depth 9 2 policies (some h) xs
      verify "shared preset" (Zlib.decode (some h) xs.length z == some xs)
  let raw := (List.range 64).flatMap (fun i => List.replicate (i%11 + 1) (UInt8.ofNat (i%17)))
  for span in [0,1,3,16] do
    let x := Cut.grid 101 [] raw
    let wire := Split.Shared.gzip 128 8 101 span policies raw
    verify "shared rows" (Split.Shared.rows x span 3 ≤ 4*Split.Shared.builds x span)
    verify "shared gzip" (Gzip.decode raw.length wire == some raw)
  IO.println s!"checked {paths} shared suffix parses, clipped ties and preset windows"

end Checks
