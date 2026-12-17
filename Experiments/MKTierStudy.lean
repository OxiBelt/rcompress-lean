import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.PaletteCeiling

namespace Experiments.MKTierStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli.Snapshots.Palette.Pool

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "layout,cap,words,largestSupport,eligible,upper,observed"
  for (m,j) in [Tile.Layout.flat,.compact].zipIdx do
    for k in [0,1,4,8,16,32,64,128,256,512,1024,2048] do
      let mut maxSize := 0
      let mut count := 0
      for len in [4:32] do
        let ws := Palette.batch w k len
        count := count+ws.length
        let book := (ws.map Palette.image).eraseDups
        maxSize := max maxSize book.length
      let upper := Palette.Pool.limit w.depths k
      let actual := Palette.Pool.used (Palette.indexed (Palette.Pool.palette m) w k)
      unless maxSize ≤ 16 && actual ≤ upper &&
          (k < 2048 || (actual == 5275 && upper == 9440)) do
        throw <| IO.userError "ceiling"
      IO.println s!"{j},{k},{count},{maxSize},{decide (maxSize ≤ 16)},{upper},{actual}"

end Experiments.MKTierStudy
