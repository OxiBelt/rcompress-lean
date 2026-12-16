import RCompress.Formats.Zstd.Templates.FrameDecode

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "window,dictionary,checksum,size,accepted,limited"
  let xs := (List.range 255).map (fun i => UInt8.ofNat (48+(i*3)%15))
  let bs := Group.blocks (Group.withTrees (fast plain) Group.identity) 128 xs
  for w in [131072,8388607,8388608,8388609] do
    for d in [0,9] do
      for sum in [none,some (XXH.checksum xs),some 0] do
        for size in [some 255,some 254,none] do
          let f := Frame.standard ⟨w,d,size,sum.isSome⟩ bs sum
          let result := Templates.readFrame http 255 f
          let good := w ≤ httpMax && d == 0 && size != some 254 && sum != some 0
          let limited := Templates.readFrame http 254 f
          unless result == decodeFrame http 255 f && result.isSome == good && limited.isNone do
            throw <| IO.userError "frame"
          IO.println s!"{w},{d},{sum.getD 4294967296},{size.getD 256},{result.isSome},{limited.isSome}"
