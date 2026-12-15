import RCompress.Cost.DualChange
import RCompress.Experiments.TrainPatterns
import RCompress.Experiments.OptionalHeaders
import RCompress.Formats.Deflate.Encode

open RCompress Deflate Deflate.Variant LZ Wire

namespace DFrameStudy

def save (dir : System.FilePath) (file : String) (xs : Bytes) :=
  IO.FS.writeBinFile (dir / file) ⟨xs.toArray⟩

def test (dir : System.FilePath) (id : Nat) (name : String) (ts : List Token) (preset : Bool) :
    IO Unit := do
  let source := if preset then ts.reverse else
    match ts.head? with
    | some (.copy ..) => Token.lit 8::ts
    | _ => ts
  let dict : Option Bytes := if preset then some [4,5,6,7,8] else none
  let k := (source.map Token.size).sum
  let ref := pack (fixedBlock true source)
  let some (out,[]) := readStream .complete 32768 (dict.getD []) k ref
    | throw <| IO.userError "reference"
  let raw := Dual.encode source
  let strict := Dual.strict source
  let gain := strict.length-raw.length
  let tail : Bytes := [91,17]
  let zz := Zlib.wrap dict id out raw
  let key := s!"{id}-{name}-{preset}"
  unless raw.length ≤ strict.length && (zlib dict).check k (zz++tail) == some (out,tail) &&
      (Zlib.read dict k (zz++tail)).isSome == (gain == 0) &&
      ((zlib dict).check k (zz.dropLast)).isNone do throw <| IO.userError "zlib"
  if preset then
    unless ((zlib none).check k zz).isNone &&
        ((zlib (some [9,5,6,7,8])).check k zz).isNone &&
        (receive .complete 32768 [] k raw).isNone do throw <| IO.userError "history"
    save dir (key++".preset") (dict.getD [])
    save dir (key++".stream") zz
  else
    let h := Experiments.OptionalHeaders.metadata id false
    let gz := Gzip.wrap h out raw
    let joined := Gzip.encode [1] ++ gz ++ Gzip.encode [2]
    unless gzip.check k (gz++tail) == some (out,tail) &&
        (Gzip.readMember k (gz++tail)).isSome == (gain == 0) &&
        allMembers (k+2) joined == some ([1]++out++[2]) &&
        (allMembers (k+1) joined).isNone &&
        (allMembers k gz.dropLast).isNone do throw <| IO.userError "gzip"
    save dir (key++".gz") gz
    save dir (key++".zz") zz
  save dir (key++".bin") out
  IO.println s!"{id},{name},{preset},{count258 source},{out.length},{raw.length},{strict.length},{gain}"
  (← IO.getStdout).flush

end DFrameStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dframe"
  IO.FS.createDirAll dir
  IO.println "id,input,preset,n258,output,compatible,strict,saved"
  for ((name,ts),i) in Dual.Examples.grid.zipIdx do
    if !args.contains "--quick" || ["none-1","tail-1","flat-80"].contains name then
      DFrameStudy.test dir i name ts false
      if count258 ts > 0 then DFrameStudy.test dir i name ts true
