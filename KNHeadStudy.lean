import RCompress.Formats.Deflate.Coupled.NibbleBooks

open RCompress Deflate Deflate.Dynamic Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,occupied,accepted,absent,distance_occupied"
  for a in List.finRange 242 do
    let b := books a
    let mut ok := 0
    for n in [:256] do
      let x := UInt8.ofNat n
      let on := decide (0 < PrefixCode.width b.literals n)
      unless on == decide (contains a x) do throw <| IO.userError "active"
      if on then ok := ok+1
    let some (book,rest) := readHeader .complete (fields a)
      | throw <| IO.userError "trees"
    unless ok == 15 && book.literals == b.literals && book.distances == [0] && rest == [] do
      throw <| IO.userError "split"
    IO.println s!"{a.val},{PrefixCode.used b.literals 15},{ok},{256-ok},{PrefixCode.used b.distances 15}"
