import RCompress.Formats.Deflate.Coupled.ShortCatalogue

open RCompress Deflate Deflate.Coupled

def main : IO Unit := do
  IO.println "id,byte,header,commands,body,block,raw"
  for i in List.finRange 24 do
    let b := Catalogue.book i
    let x := Catalogue.byte i
    let ts := [LZ.Token.lit x]
    let wire := b.raw ts
    unless b.fields.length == 87 && b.bitCount ts == 92 && wire.length == 12 &&
        inflate 1 wire == some [x] do throw <| IO.userError "catalogue"
    IO.println s!"{i.val},{x.toNat},{b.fields.length},{(Catalogue.program i).length},{usedBits b x},{b.bitCount ts},{wire.length}"
