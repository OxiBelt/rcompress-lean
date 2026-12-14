import RCompress.Cost.FiveBytes

open RCompress PrefixCode Threshold Slice Wire
namespace ZPeakStudy

def words (B w : Nat) : IO Unit := do
  let d := Packed.table (direct B w 8)
  let mut histogram := Array.replicate 6 0
  let mut data := 0
  let mut live := 0
  for (row,j) in d.zipIdx do
    for (cell,i) in row.zipIdx do
      let n := span B j (i+2)
      if n > 0 then live := live+1
      let stride := cell.stride
      unless cell.bytes.size == (n*stride+7)/8 do throw <| IO.userError "stride"
      for idx in [:n] do
        let size := IndexBits.needed (8*data+stride*idx) stride
        unless size ≤ 5 do throw <| IO.userError "size"
        histogram := histogram.modify size (· + 1)
      data := data+cell.bytes.size
  let some packed := Packed.compact d | throw <| IO.userError "offset"
  unless data == packed.data.size && data == (if B == 254 then 55928 else 19887) &&
      histogram[5]! > 0 do throw <| IO.userError "payload"
  IO.println s!"{B},{live},{histogram[1]!},{histogram[2]!},{histogram[3]!},{histogram[4]!},{histogram[5]!},{data},{packed.directory.size}"

end ZPeakStudy

def main : IO Unit := do
  IO.println "budget,live,one,two,three,four,five,data,directory"
  ZPeakStudy.words 254 36
  ZPeakStudy.words 127 32
