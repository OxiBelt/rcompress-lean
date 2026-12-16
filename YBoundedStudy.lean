import RCompress.Formats.Zstd.Reverse.AnchorRelaxation

open RCompress LZ Zstd Backward Backward.Anchor Anchor.Cycle

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/offset-deficit"
  IO.FS.createDirAll root
  IO.println "n,input,commands,quote,payload,deficit,frame"
  for n in [1,2,3,4,5,8,12,16,24,32] do
    let ts := Cycle.parse n
    let v := Cycle.source n
    let offer := Joined.Stored.Wire.offer noTracks ts
    let bytes := plainHeader.bytes ++ (offer.block true).bytes
    let price := Anchor.quote initial ts
    let charged := offer.payload.length
    unless charged == price+2*n && charged == Joined.Stored.measured ts &&
        bytes.length == charged+9 && (probe initial ts).isNone do
      throw <| IO.userError "deficit"
    for rule in [WindowRule.rfc,.inclusive] do
      unless Zstd.decode (Group.profile rule) v.length bytes == some v do
        throw <| IO.userError "roundtrip"
    IO.FS.writeBinFile (root / s!"{n}.zst") ⟨bytes.toArray⟩
    IO.FS.writeBinFile (root / s!"{n}.bin") ⟨v.toArray⟩
    IO.println s!"{n},{v.length},{Joined.count ts},{price},{charged},{charged-price},{bytes.length}"
