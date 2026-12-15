import RCompress.Formats.Container.PeakCounterexample

open RCompress RCompress.Container Placement Trade Joint.Examples
namespace MTrueStudy

def hex (b : UInt8) : String :=
  let table := "0123456789abcdef".toList
  String.ofList [table[b.toNat/16]!,table[b.toNat%16]!]

def run (p : Policy) (s : Brotli.Standard) : IO Unit := do
  for a in Trade.live triple do
    let xs := render triple p.profile a
    let b := Joint.reprice triple a
    let value := Stream.Pressure.cost p s 0 Stream.full xs
    unless unpack p s 0 xs == some [[],[],[]] && value == b.cost.queue && xs.length == 42 do
      throw <| IO.userError "case"
    for i in [:xs.length+1] do
      let result := Stream.Packed.decode true p s 0 Stream.full [xs.take i,[],xs.drop i]
      unless result.map (fun r => r.1.visible) == some [[],[],[]] do
        throw <| IO.userError "prefix"
    IO.println s!"{p.profile.convention == .ordering},{a.query},{a.pos},{a.cost.queue},{value},{a.cost.available},{full.contains b},{restricted.contains b},{String.join (xs.map hex)}"

end MTrueStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,query,offset,headers,peak,available,efficient,restricted,hex"
  for c in [Convention.main,.ordering] do MTrueStudy.run {profile := ⟨c,false⟩} s
