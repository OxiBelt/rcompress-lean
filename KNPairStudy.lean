import RCompress.Formats.Deflate.Coupled.NibbleWord

open RCompress LZ Wire Deflate Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,words,wire_bits,payload_capacity,decoded"
  for a in List.finRange 242 do
    let xs := (List.range' a.val 15).map UInt8.ofNat
    let b := model a
    let bits := canonical a xs
    let codes := (List.range 16).flatMap (high 4)
    unless bits == codes && bits == b.payload (xs.map Token.lit) &&
        readBody b.books.ll b.books.dd 16 (bits++[false]) ==
          some (xs.map Token.lit,[false]) do throw <| IO.userError "canonical"
    IO.println s!"{a.val},16,{bits.length},{bits.length/8},true"
