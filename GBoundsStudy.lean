import RCompress.Formats.Gzip.ValidationBounds

open RCompress Gzip Gzip.Subfields
namespace GBoundsStudy
open Check

def trial (n : Nat) : IO Unit := do
  let raw := sample n
  let full := reads raw.toArray 0 raw.length
  let chosen := (visible n).length
  unless full == 3*n && chosen+(n-16320) == full && raw.length == 4*n do
    throw <| IO.userError "accounting"
  let mut cases := 0
  let mut least := full
  let mut largest := 0
  for seed in [0,1,2,3,15,31,32,63,64,127,128,191,223,254,255] do
    let a := scatter n seed
    unless inspect a n && adaptive a && accept a.toList do throw <| IO.userError "mask"
    let baseline := reads a 0 a.size
    least := min least baseline
    largest := max largest baseline
    cases := cases+1
  if n > 0 then
    let last := raw.toArray.set! (raw.length-1) 1
    let bad := raw.toArray.set! 1 0
    unless !adaptive last && !adaptive bad do throw <| IO.userError "malformed"
  IO.println s!"{n},{raw.length},{full},{chosen},{full-chosen},{cases},{least},{largest}"

end GBoundsStudy

def main : IO Unit := do
  IO.println "items,bytes,ordinary,dense,saved,alternatives,min_ordinary,max_ordinary"
  for n in [0,1,2,128,16318,16319,16320,16321,16322,16351,16382,16383] do
    GBoundsStudy.trial n
