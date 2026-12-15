import RCompress.Formats.Gzip.ValidationCharge

open RCompress Gzip Gzip.Subfields
namespace GPriceStudy
open Check

def test (n : Nat) : IO Unit := do
  let base := baseline (4*n)
  let chosen := Check.greedy n
  let original := (sample n).toArray
  let raw := play original base 0
  let target := play original chosen 0
  let alt := if n > 16320 then original.set! 3 255 else original
  let normal := play alt base 0
  let high := play alt chosen 0
  unless raw == (true,3*n) && target == (true,3*n-(n-16320)) && target == high &&
      normal == (true,reads alt 0 alt.size) && (target.2 == raw.2 || 508+normal.2 ≤ high.2) do
    throw <| IO.userError "decision tree"
  if n > 0 then
    let bad := original.set! 1 0
    let late := original.set! (4*n-1) 255
    unless !(play bad chosen 0).1 && !(play late chosen 0).1 do throw <| IO.userError "fallback"
  IO.println s!"{n},{4*n},{raw.2},{target.2},{normal.2},{high.2},{raw.2-target.2},{high.2-normal.2}"

end GPriceStudy

def main : IO Unit := do
  IO.println "items,bytes,base,dense,base_far,dense_far,gain,penalty"
  for n in [0,1,12,16320,16321,16322,16330,16360,16382,16383] do GPriceStudy.test n
