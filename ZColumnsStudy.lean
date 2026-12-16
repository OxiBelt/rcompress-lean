import RCompress.Formats.Zstd.Joint.KeyColumns

open RCompress Zstd.Joined.Stored.Compact.Layout Octets

def main : IO Unit := do
  IO.println "keys,rows_bytes,columns_bytes,reads,unaligned_8,cross64"
  for n in [0,1,2,7,8,13,15,16,63,64,65,128,257] do
    let xs := ((List.range n).map fun i =>
      BitVec.ofNat 40 ((i+1)*(i+3)*0x102030405)).toArray
    let r := rows xs
    let c := columns xs
    unless r.size == 5*n && c.size == r.size do throw <| IO.userError "size"
    let mut unaligned := 0
    let mut cross := 0
    for i in [:n+2] do
      unless readRow r i == xs[i]? && c.read i == xs[i]? do throw <| IO.userError "index"
      if i < n then
        if (5*i)%8 != 0 then unaligned := unaligned+1
        if (5*i)%64 > 59 then cross := cross+1
    IO.println s!"{n},{r.size},{c.size},{n+2},{unaligned},{cross}"
