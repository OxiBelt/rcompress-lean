import RCompress.Formats.Deflate.Learned.DistanceWitness

open RCompress Wire Deflate Deflate.Learned

def main : IO Unit := do
  let b := Extreme.book
  let bits := Training.header b
  let tag := [true,false,false,true,true]
  let some (back,rest) := Dynamic.readHeader .complete (bits++tag) |
    throw <| IO.userError "header"
  unless rest == tag && back.literals == b.literals && back.distances == b.distances &&
      Learned.alphabet b == Extreme.prices do throw <| IO.userError "shape"
  IO.println "symbol,base,high,width,extra,active,price,index,header_bits"
  for (row,i) in offsets.zipIdx do
    let size := Learned.width b i
    let price := charge b i
    let place := if size == 0 then "" else toString (Learned.index (hole b) price)
    let rate := if size == 0 then "" else toString price
    IO.println s!"{i},{row.base},{row.last},{size},{row.width},{size != 0},{rate},{place},{bits.length}"
