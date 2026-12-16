import RCompress.Formats.Deflate.Learned.LearnedEnvelope

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "width,limit,kept,bands,far_distinct,shared_keys"
  let endpoints := offsets.flatMap fun t => [t.base,t.last]
  for w in [1,2,3,4,5,6,8,9,16,17,32,64,128,256,1024,4096,6145,8193,8194,16384,16385] do
    let xs := Skyline.choices w
    let zs := Skyline.keep Extreme.book w xs
    let types := (zs.map symbol).eraseDups
    let keys := (zs.map (Skyline.key Extreme.book w)).eraseDups
    let all := Skyline.keep Extreme.book w endpoints
    unless zs.length == Skyline.slots w && keys.length == zs.length &&
        types.length == zs.length && xs.all zs.contains do throw <| IO.userError "tight"
    IO.println s!"{w},{Skyline.slots w},{zs.length},{types.length},{all.length},{keys.length}"
