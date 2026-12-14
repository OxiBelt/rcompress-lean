import RCompress.Formats.Deflate.VariantMembers
import RCompress.Formats.Deflate.VariantZlib
import RCompress.Experiments.AliasVector
import RCompress.Experiments.OptionalHeaders

open RCompress Deflate Wire
namespace DPermitStudy

def save (dir : System.FilePath) (file : String) (x : Bytes) :=
  IO.FS.writeBinFile (dir / file) ⟨x.toArray⟩

def pair (dir : System.FilePath) (id : Nat) (name : String) (raw expected : Bytes)
    (alias : Bool) : IO Unit := do
  let h := Experiments.OptionalHeaders.metadata id false
  let gz := Gzip.wrap h expected raw
  let zz := Zlib.wrap none id expected raw
  let k := expected.length
  let suffix : Bytes := [239,7]
  let file := Gzip.encode [43]++gz++Gzip.encode [17]
  unless Variant.gzip.check k (gz++suffix) == some (expected,suffix) &&
      (Variant.zlib none).check k (zz++suffix) == some (expected,suffix) &&
      (Gzip.decode k gz).isSome == !alias && (Zlib.decode none k zz).isSome == !alias &&
      Variant.allMembers (k+2) file == some ([43]++expected++[17]) &&
      (Variant.allMembers (k+1) file).isNone && (Variant.allMembers (k+2) (file++suffix)).isNone do
    throw <| IO.userError "frame"
  for offset in [4,8] do
    let bad := gz.modify (gz.length-offset) (· ^^^ 1)
    unless (Variant.allMembers k bad).isNone do throw <| IO.userError "gzip checksum"
  unless ((Variant.zlib none).check k (zz.modify (zz.length-1) (· ^^^ 1))).isNone do
    throw <| IO.userError "zlib checksum"
  let key := s!"{name}-{id}"
  save dir (key++".gz") gz
  save dir (key++".zz") zz
  save dir (key++".bin") expected
  IO.println s!"{id},{name},{alias},{expected.length},{raw.length},{gz.length},{zz.length}"

def dictionary (dir : System.FilePath) : IO Unit := do
  let msg : Bytes := List.replicate 258 65
  for n in [1,256,32769] do
    let d := List.replicate n (65 : UInt8)
    let raw := pack ([true,true,false]++Variant.other fixedLL fixedD 1++emit fixedLL fixedD none)
    let zz := Zlib.wrap (some d) 3 msg raw
    let k := msg.length
    unless (Variant.zlib (some d)).check k zz == some (msg,[]) &&
        ((Variant.zlib none).check k zz).isNone &&
        ((Variant.zlib (some (d.set 0 66))).check k zz).isNone &&
        ((Variant.zlib (some d)).check 257 zz).isNone && (Zlib.decode (some d) k zz).isNone do
      throw <| IO.userError "preset"
    save dir s!"{n}.preset" d
    save dir s!"{n}.stream" zz
    save dir s!"{n}.bin" msg

end DPermitStudy

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "output directory"
  IO.FS.createDirAll dir
  DPermitStudy.dictionary dir
  IO.println "case,book,alias,output,raw,gzip,zlib"
  let mut i := 0
  for (name,b) in Variant.Examples.books do
    let some hdr := Dynamic.write .complete b | throw <| IO.userError "header"
    for dynamicAlias in [false,true] do
      if !dynamicAlias && Variant.ordinary b == 0 then continue
      for fixedAlias in [false,true] do
        for n in [1:9] do
          let (raw,_) := Variant.Examples.stream b hdr n dynamicAlias fixedAlias
          DPermitStudy.pair dir i name raw (Variant.Examples.output n) (dynamicAlias || fixedAlias)
          i := i+1
