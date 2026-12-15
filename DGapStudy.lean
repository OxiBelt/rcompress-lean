import RCompress.Cost.GapWire
import RCompress.Formats.Deflate.TrainedWriter
import RCompress.Formats.Gzip.Member

open RCompress LZ Wire Deflate Deflate.Variant Deflate.Surplus
namespace DGapStudy

/-- Send a training case with the original final length, changing
    only the length extra field in the alternate case. -/
def write (b : Dynamic.Books) (k : Nat) (merged : Bool) : Bytes :=
  let dict := Training.tables b
  let lead := true::false::true::Dual.code b
  let start := Writer.feed 64 Training.flag {} lead
  let data := Writer.feed 64 (Training.field dict) start ((symbols k false).dropLast)
  let last := if merged then alternate b 1 else Variant.standard b 1
  let endAt := Writer.feed 64 Training.flag data last
  (Writer.push 64 endAt (Training.ending dict)).finish

def trial (dir : System.FilePath) (k : Nat) (merged : Bool) : IO Nat := do
  let source := symbols k false
  let book := Training.train (symbols k merged)
  let raw := write book k merged
  let output := digitBlock k ++ List.replicate (257*k+258) (13 : UInt8)
  let head := Dual.code book
  let total := bodyBits k merged
  let expected := (head.length + total + 10)/8
  let trueLength := if merged then Learn.charge (symbols k true) + 5 else Learn.charge source
  unless trueLength+Learn.common source == total && raw.length == expected &&
      output.length == 33023*k+258 do throw <| IO.userError "price"
  let true::false::true::bits := unpack raw | throw <| IO.userError "tag"
  let some (decoded,data) := Dynamic.readHeader .complete bits | throw <| IO.userError "header"
  let mut rest := data
  for t in source do
    let some (some x,r) := Variant.read decoded.ll decoded.dd rest | throw <| IO.userError "item"
    unless x == t do throw <| IO.userError "token"
    rest := r
  let some (none,pad) := Variant.read decoded.ll decoded.dd rest | throw <| IO.userError "end"
  unless pad.length < 8 && data.length == total+pad.length do throw <| IO.userError "boundary"
  let file := Gzip.wrap {} output raw
  let id := s!"{k}-{merged}"
  IO.FS.writeBinFile (dir / (id++".gz")) ⟨file.toArray⟩
  IO.FS.writeBinFile (dir / (id++".bin")) ⟨output.toArray⟩
  IO.println s!"{k},{merged},{output.length},{source.length},{trueLength},{total},{head.length},{raw.length}"
  (← IO.getStdout).flush
  return raw.length

end DGapStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dgap"
  IO.FS.createDirAll dir
  IO.println "scale,merged,bytes,tokens,priced_ll,body,header,raw"
  for k in [1,2,3,4,5,6,7,8,12,16] do
    if args.contains "--quick" && k != 1 && k != 8 then continue
    let _ ← DGapStudy.trial dir k false
    let _ ← DGapStudy.trial dir k true
