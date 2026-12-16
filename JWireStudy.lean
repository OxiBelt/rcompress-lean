import RCompress.Formats.Deflate.Learned.LearnedFrontier

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned Wire

def main : IO Unit := do
  let h : Bytes := [0,1,0,1]
  let suffix : Bytes := [255,85,34]
  let models := [trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4],Learned.dense,trained [.lit 0]]
  IO.println "book,n,bits,bytes,padding,alignments"
  let mut pads : List Nat := []
  for (b,k) in models.zipIdx do
    for n in [:10] do
      let v := if k = 2 then List.replicate n 0 else (List.range n).map fun i => UInt8.ofNat (i%2)
      let r : Learned.Request := ⟨h,v,7,if k = 2 then 0 else 9,4,9⟩
      let xs := Reach.schedule b .widths .binary r
      unless !xs.isEmpty do throw <| IO.userError "empty"
      for x in xs do
        let data := b.encode true x.tokens
        let raw := b.raw x.tokens
        let pad := padding data.length
        pads := pad::pads
        unless x.price.1 == data.length && raw.length == (data.length+7)/8 &&
            readStream .complete 32768 h n raw.dropLast == none do throw <| IO.userError "length"
        for code in [:2^pad] do
          let wire := pack (data ++ low pad code)
          unless readStream .complete 32768 h n (wire++suffix) == some (v,suffix) do
            throw <| IO.userError "suffix"
        IO.println s!"{k},{n},{data.length},{raw.length},{pad},{2^pad}"
  unless (List.range 8).all pads.contains do throw <| IO.userError "padding coverage"
