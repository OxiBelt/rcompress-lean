import RCompress.Algorithms.Waves.ShortcutBands

open RCompress LZ LZ.Wave Shortcut.Bands

namespace WBandStudy

def changes : List Op → Nat
  | [] => 0
  | [_] => 1
  | a::b::xs => (if a == b then 0 else 1)+changes (b::xs)

def test (d : Nat) : IO Unit := do
  let mut bytes := 0
  let mut total := 0
  let mut peak := 0
  let mut same := 0
  let mut cases := 0
  for c in [d,d+1,2*d-1,2*d,5*d,16*d,64*d,4096] do
    for n in (List.range 49)++[64,128,257,258,512] do
      let rs := bands c d n
      let xs := Shortcut.copy c d n
      unless expand rs == xs && rs.length == changes xs &&
          rs.length ≤ min n (c/d) && rs.all (fun r => 0 < r.count && r.distance ≤ c) do
        throw <| IO.userError "run representation"
      if n > 0 && n == rs.length then same := same+1
      total := total+rs.length
      bytes := bytes+n
      peak := max peak rs.length
      cases := cases+1
  IO.println s!"{d},{cases},{bytes},{total},{peak},{same}"

end WBandStudy

def main : IO Unit := do
  IO.println "distance,controls,operands,runs,peak_runs,nonempty_no_reduction"
  for d in (List.range' 1 20)++[31,32,33,64,127,257,513] do WBandStudy.test d
