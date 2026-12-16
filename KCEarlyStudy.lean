import RCompress.Formats.Deflate.Coupled.ReachableBytes

open RCompress Deflate Deflate.Coupled Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "value,options,possible,selected_bits,decoded"
  for n in [:256] do
    let x := UInt8.ofNat n
    let ts := [LZ.Token.lit x]
    let options := (menu.filter fun b => decide (0 < PrefixCode.width b.books.literals n)
      && (b.raw ts).length ≤ 12).length
    let on := decide (Region n)
    unless on == decide (options > 0) do throw <| IO.userError "menu"
    if on then
      let b := pick x
      let raw := b.raw ts
      unless raw.length == 12 && inflate 1 raw == some [x] do throw <| IO.userError "pick"
      IO.println s!"{n},{options},true,{b.bitCount ts},true"
    else
      IO.println s!"{n},0,false,-,-"
