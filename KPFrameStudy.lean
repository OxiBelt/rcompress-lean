import RCompress.Formats.Zstd.Templates.FrameWriter

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "parser,requested,letters,blocks,bytes,explicit,window,decoded"
  for (src,id) in [Group.identity,Group.greedy 128 4].zipIdx do
    for request in [0,32,257,131072,150000] do
      for n in [0,5,31,33,64,128,257] do
        let xs := (List.range n).map (fun i => UInt8.ofNat (48+(i*7+i/5)%16))
        let v := Templates.frame Templates.plain src request xs
        let base := Group.frame (Group.engine src false) request xs
        let rows := Group.blocks (Templates.engine Templates.plain src) request xs
        unless (Zstd.decode (Group.profile .rfc) n v == some xs) &&
            (Zstd.decode (Group.profile .inclusive) n v == some xs) &&
            v.length ≤ base.length && (request != 131072 || v.length ≤ (encodePlain xs).length) do
          throw <| IO.userError "profile"
        IO.println s!"{id},{request},{n},{rows.length},{v.length},{base.length},{plainHeader.meaning.window},true"
