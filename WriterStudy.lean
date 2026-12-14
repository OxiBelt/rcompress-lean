import RCompress.StudyBase

open RCompress Wire LZ Deflate

def run (name : String) (xs : Bytes) : IO Unit := do
  let ts := Graph.encode limits 65536 16 [] xs
  let widths := 3 :: (ts.map (fun t => (Packed.token t).size) ++ [7])
  let price := Packed.bytesFor ts
  for cap in [38,48,56,64] do
    let actual := Grouping.plan cap {} widths
    let reserve := widths.foldl (Grouping.reserve cap) {}
    let measured := Packed.block cap ts
    unless measured.length == price && actual.total ≤ reserve.state.total do
      throw <| IO.userError "wrong writer charge"
    IO.println s!"{name},{xs.length},{ts.length},{price},{cap},{reserve.state.total},{actual.total},{reserve.state.total-actual.total}"

def main (args : List String) : IO Unit := do
  IO.println "input,n,tokens,wire_bytes,capacity,reserved,actual,saved"
  if args.isEmpty then
    for n in [16,256,2048,16384] do
      run s!"flat-{n}" (List.replicate n 0)
  for f in args do
    run ((System.FilePath.mk f).fileName.getD f) (← IO.FS.readBinFile f).toList
