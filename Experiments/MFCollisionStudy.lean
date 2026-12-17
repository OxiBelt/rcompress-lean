import RCompress.Formats.Brotli.Segmentation.InvisibleDifference

namespace Experiments.MFCollisionStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "prefix,first,second,third,permitsLast,aliased,representative"
  let mut found := 0
  for p in [:125] do
    let a := Tile.sample p
    let b := Tile.sample (p+500)
    let same := signature a == signature b
    let active := arrives a
    unless same == !active && same == hidden p && eraseLast p == p &&
        (eraseLast (p+500) == p) == same do throw <| IO.userError "alias"
    if same then found := found+1
    IO.println s!"{p},{digit 5 p 0},{digit 5 p 1},{digit 5 p 2},{active},{same},{eraseLast (p+500)}"
  unless found == 32 && (representatives.map (fingerprint ∘ Tile.sample)).eraseDups.length == 593 do
    throw <| IO.userError "representatives"

end Experiments.MFCollisionStudy
