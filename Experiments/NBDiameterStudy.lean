import RCompress.Formats.Zlib.Preset.AgreementEdges

namespace Experiments.NBDiameterStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "class,members,threshold,rotations,denied,witnesses"
  for i in List.finRange 11 do
    let (d,e) := examplePair i
    let ds := [d,e,e,d,e]
    let mut witnesses := 0
    let mut denied := 0
    for j in [:ds.length] do
      let rotated := ds.drop j ++ ds.take j
      let x := rotated.headD []
      let group := Group.scan x rotated.tail
      let some y := rotated.find? (fun b => Signature.tag x b == group.code) |
        throw <| IO.userError "minimum"
      unless group.code == i.val do throw <| IO.userError "rotation"
      for k in List.finRange 11 do
        let q := Signature.query k
        if q.demand ≤ group.code then continue
        denied := denied+1
        let some body := Preset.separate q.head q.credit x y | throw <| IO.userError "no witness"
        let frame := q.head.bytes ++ body
        unless body.length ≤ q.raw+8 && Zlib.decode (some x) q.credit frame !=
            Zlib.decode (some y) q.credit frame do throw <| IO.userError "separator"
        witnesses := witnesses+1
    IO.println s!"{i.val},{ds.length},{Signature.tag d e},{ds.length},{denied},{witnesses}"

end Experiments.NBDiameterStudy
