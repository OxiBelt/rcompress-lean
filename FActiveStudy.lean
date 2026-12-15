import RCompress.Formats.Deflate.JointActivation

open RCompress LZ LZ.Wave Deflate Deflate.JointFixed

namespace FActiveStudy

def test (w top : Nat) : IO Unit := do
  let ss : List Span := (List.range' 1 128).map fun d =>
    ⟨d,3,min top (3+(d*d+7*d)%(max 1 top))⟩
  let k := top-2
  let q := Calendar.build top ss
  let got := Calendar.run w top q k
  let mut visits := 0
  let mut count := 0
  let mut naive := 0
  for n in [3:top+1] do
    let ds := (ss.filter (fun s => decide (n ≤ s.hi))).map Span.distance
    let present := Calendar.active top q (top+1-n)
    let direct := Buckets.select w ds
    let fromTable := (got.tokens.filter (byLength n))
    unless ds.length == present.length && ds.all present.contains &&
        fromTable == direct.map (fun d => Token.copy d n) do
      throw <| IO.userError "event"
    let live := (Calendar.run w top q (top+1-n)).live
    unless live == Buckets.build w ds do throw <| IO.userError "bank"
    visits := visits+(Calendar.read q n).length
    naive := naive+ds.length
    count := count+direct.length
  unless visits == (if top ≥ 3 then ss.length else 0) &&
      got.tokens.length == count do throw <| IO.userError "count"
  IO.println s!"{w},{top},{visits},{naive},{got.tokens.length},{got.live.size}"

end FActiveStudy

def main : IO Unit := do
  IO.println "width,top,updates,naive_offers,emitted,slots"
  for w in [1,2,4,8,16,32,64,128] do
    for n in [0,3,4,7,12,24,32,64,128,258] do FActiveStudy.test w n
