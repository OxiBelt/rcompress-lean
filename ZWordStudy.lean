import RCompress.Formats.Zstd.Joint.KeyOctets

open RCompress Zstd.Joined.Stored.Compact.Layout Octets

def main : IO Unit := do
  IO.println "group,which,value,b0,b1,b2,b3,b4"
  for g in [:groups 128] do
    for (n,h) in [start 128 g,start 128 (g+1)-1].zipIdx do
      let v := BitVec.ofNat 40 n
      let w := Octets.split v
      let independent := (List.range 5).map (fun i => UInt8.ofNat ((n >>> (i*8)) &&& 255))
      unless w.bytes == independent && w.merge == v && w.number == n do
        throw <| IO.userError "octets"
      IO.println s!"{g},{h},{n},{w.a},{w.b},{w.c},{w.d},{w.e}"
