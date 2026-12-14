import RCompress.Spec.Interpretations
import RCompress.Experiments.Weights
import RCompress.Formats.Gzip.Member
import RCompress.Formats.Zstd.ProjectionExact

open RCompress Wire
namespace ReadingStudy

def save (dir : System.FilePath) (name ext : String) (data expected : Bytes) (valid : Bool) : IO Unit := do
  let got := if ext == "gz" then Gzip.decode expected.length data
    else Zstd.decode Zstd.http expected.length data
  unless got == (if valid then some expected else none) do throw <| IO.userError name
  IO.FS.writeBinFile (dir / s!"{name}.{ext}") ⟨data.toArray⟩
  IO.FS.writeBinFile (dir / s!"{name}.bin") ⟨expected.toArray⟩
  IO.println s!"{name},{ext},{data.length},{expected.length},{valid}"

def copy (symbol width value : Nat) :=
  pack (true::true::false::(Deflate.fixedWord 65++Deflate.fixedWord symbol++
    low width value++high 5 0++Deflate.fixedWord 256))

def compressed (payload : Bytes) :=
  Zstd.plainHeader.bytes ++ (Zstd.Block.mk true 2 payload.length payload).bytes

def casesFor (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "name,type,bytes,output,accepted"
  for (s,w,x,n) in [(277,4,14,81),(277,4,7,74),(284,5,30,257),(284,5,31,258),(285,0,0,258)] do
    let msg := List.replicate (n+1) (65 : UInt8)
    save dir s!"length-{s}-{x}" "gz" (Gzip.wrap {} msg (copy s w x)) msg (!(s == 284 && x == 31))
  for (x,s,t) in [(16,5,4),(1,4,5)] do
    let payload := Zstd.Literals.header 2 4 6 false ++ Experiments.Weights.exampleHeader ++
      [UInt8.ofNat x,13,0]
    save dir s!"literal-{x}" "zst" (compressed payload) [0,1,s,t] true
  let some seqs := Zstd.Seq.standard [⟨1,4,3⟩] | throw <| IO.userError "sequence"
  for j in [:4] do
    let value := Zstd.Literals.store [65] ++ seqs.set 1 (UInt8.ofNat j)
    save dir s!"mode-{j}" "zst" (compressed value) [65,65,65,65] (j == 0)
  for count in [[0],[128,0],[128,0,0]] do
    let value := Zstd.Literals.store [65]++count
    save dir s!"zero-{count.length}" "zst" (compressed value) [65] (count.length == 1)
    unless (Zstd.Compact.decodeWith .numeric Zstd.http 1 (compressed value)).isSome ==
        decide (count.length ≤ 2) do throw <| IO.userError "numeric"
  for i in [0,1] do
    let header := Zstd.RawHeader.mk ⟨0,true,false,false,0⟩ 0 0 0
    let field := little 4 (Zstd.XXH.checksum [65] ^^^ i)
    let wire := header.bytes++(Zstd.Block.mk true 0 1 [65]).bytes++field
    save dir s!"checksum-{i}" "zst" wire [65] (i == 0)

end ReadingStudy

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "output directory"
  ReadingStudy.casesFor dir
