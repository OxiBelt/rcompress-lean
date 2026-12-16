import RCompress.Formats.Zstd.Joint.LiteralState

open RCompress LZ LZ.Wave.Alphabet Zstd Zstd.Joined Stored

def main : IO Unit := do
  IO.println "count,shape,single,live_count,charged_bytes,final_bytes,total,wire"
  for n in [0,1,2,31,32,33,4095,4096,4097,65536,131072] do
    for k in [:2] do
      let xs := if k = 0 then List.replicate n 41 else
        (List.range n).map (fun i => UInt8.ofNat (i%3))
      let u := single xs
      let count := xs.foldl (fun m _ => bucket (m+1)) 0
      let early := xs.foldl (fun m _ => m+payload u 1) 0
      let final := header u count
      let actual := (Literals.store xs).length
      unless count == bucket n && early + final == actual &&
          literalPrice u n == actual do throw <| IO.userError "size"
      IO.println s!"{n},{k},{u},{count},{early},{final},{early+final},{actual}"
