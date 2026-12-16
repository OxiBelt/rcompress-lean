import RCompress.Formats.Deflate.Coupled.TinyWitness

import RCompress.Formats.Deflate.PackedColumns

open RCompress LZ Deflate Deflate.Coupled Deflate.Learned

def main : IO Unit := do
  IO.println "book,header,payload,total,bytes,optimal_header,active_ll,active_distances"
  let input := [Token.lit 253]
  for (b,i) in [taller,smaller,trained input].zipIdx do
    let exact := Describe.Number.Cache.Packed.bits b.books
    let raw := b.raw input
    let count := b.bitCount input
    let data := usedBits b 253
    unless 93 ≤ count && (data != 2 || count ≥ 98) && exact.length ≤ b.fields.length &&
        inflate 1 raw == some [253] do throw <| IO.userError "coupled"
    if i < 2 then
      unless exact.length == b.fields.length do throw <| IO.userError "header"
    let left := b.books.literals.countP (· != 0)
    let right := b.books.distances.countP (· != 0)
    IO.println s!"{i},{b.fields.length},{data},{count},{raw.length},{exact.length},{left},{right}"
