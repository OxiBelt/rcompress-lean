import RCompress.Formats.Zstd.Joint.PhysicalMenu

open RCompress LZ Wave Zstd Zstd.Joined Stored Stored.Wire

def main : IO Unit := do
  IO.println "case,length,width,history,coded,menu,plain_kind,smallest,largest"
  let data : List Bytes := [[],[1],[0,1,0,1],List.replicate 10 1,
    (List.range 15).map (fun i => UInt8.ofNat (i%4)),
    (List.range 28).map (fun i => UInt8.ofNat ((i+i/9)%3))]
  for (v,id) in data.zipIdx do
    for width in [4,8] do
      for cap in [0,8,32] do
        let r : Joined.Request := ⟨v,17,3,width,cap⟩
        let raw := selectBlock true v
        let options := Wire.menu Compact.boxes r
        let full := Compact.boxes.search r
        let sizes := options.map fun x => (fee r x).1
        for x in options do
          for last in [false,true] do
            let (b,_) := emit r noTracks last x
            unless Block.read 131072 b.bytes == some (b,[]) && b.last == last &&
              b.bytes.length == (fee r x).1 && direct r x == some v &&
              b.bytes.length ≤ raw.bytes.length do throw <| IO.userError "choice"
        IO.println s!"{id},{v.length},{width},{cap},{full.length},{options.length},{raw.kind},{sizes.min?.getD 0},{sizes.max?.getD 0}"
