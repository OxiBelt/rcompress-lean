import RCompress.Formats.Deflate.DSharpModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dsharp"
  IO.FS.createDirAll dir
  IO.println "id,source,header_bits,compressed,gzip,mandatory,a,b,c,d,e,full"
  for (v,i) in (Trial.center::Trial.alternatives).zipIdx do
    let some b := Trial.book v | throw <| IO.userError "book"
    let some h := Dynamic.write .complete b | throw <| IO.userError "header"
    let xs := Trial.sample b
    let raw := Trial.emitBlock b h
    let member := Gzip.wrap {} xs raw
    unless Trial.view b == v && Trial.check v && xs.length == v.eval 1 0 &&
        Gzip.decode xs.length member == some xs &&
        (Gzip.decode (xs.length-1) member).isNone do throw <| IO.userError "wire"
    IO.FS.writeBinFile (dir / s!"{i}.bin") ⟨xs.toArray⟩
    IO.FS.writeBinFile (dir / s!"{i}.gz") ⟨member.toArray⟩
    IO.println s!"{i},{xs.length},{h.length},{raw.length},{member.length},{v.fixed},{v.a},{v.b},{v.c},{v.d},{v.e},{v.full}"
