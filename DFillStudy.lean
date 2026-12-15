import RCompress.Formats.Deflate.DFillModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse Nines PrefixCode

namespace DFillStudy

def test (dir : System.FilePath) (i : Nat) : IO Unit := do
  let mut total := 0
  let mut sent := 0
  let mut nine := 0
  let mut active := 0
  let mut size := 0
  let mut fields := 0
  for (x,j) in (seeds i).zipIdx do
    let ls := assign x.left
    let ds := finish x.right
    let some b := Dynamic.make .complete 286 (ls ++ ds) | throw <| IO.userError "invalid"
    unless used ls 15 == 32768 && used ds 15 == 32768 && width ls 256 > 0 &&
         b.literals == ls && b.distances == ds &&
         stats (batches (Joint.input b)) 9 == x.goal do throw <| IO.userError "tree"
    if width ls 256 == 9 then nine := nine+1
    if width ds 29 > 0 then active := active+1
    total := total+1
    if j%53 == 0 then
      let some h := Dynamic.write .complete b | throw <| IO.userError "header"
      let data := Nines.payload b
      let file := Gzip.wrap {} data (Nines.bytes b h)
      unless Gzip.decode data.length file == some data do throw <| IO.userError "read"
      IO.FS.writeBinFile (dir / s!"{i}-{j}.bin") ⟨data.toArray⟩
      IO.FS.writeBinFile (dir / s!"{i}-{j}.gz") ⟨file.toArray⟩
      size := size+file.length
      fields := fields+h.length
      sent := sent+1
  IO.println s!"{i+1},{total},{nine},{active},{sent},{size},{fields}"

end DFillStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dfill"
  IO.FS.createDirAll dir
  IO.println "residue,complete,eob_width_nine,last_distance_active,sent,gzip_bytes,header_bits"
  for i in [:5] do DFillStudy.test dir i
