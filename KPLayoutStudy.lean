import RCompress.Formats.Zstd.Templates.PayloadExtent

open RCompress Zstd Zstd.Huffman
def main : IO Unit := do
  IO.println "size,four,body,reuse_header,fresh_header,max_tagged"
  for n in [0,1,5,6,31,32,512,1000,1022,1023,1024,1025,16382,16383,16384,16385,65536,131071,131072] do
    let f := Literals.layout n
    let s := Templates.size n
    let raw := (Literals.header 3 n s f).length
    let new := (Literals.header 2 n (14+s) f).length
    unless raw == Literals.fee n && new == raw &&
        decide (Literals.Encodable n (14+s) f) do throw <| IO.userError "literal header"
    IO.println s!"{n},{f},{s},{raw},{new},{new+14+s}"
