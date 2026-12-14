import RCompress.Cost.StrictRepair
import RCompress.Experiments.AliasVector

open RCompress Deflate Deflate.Variant Deflate.Variant.Repair Wire

namespace DBridgeStudy

def all : List Record → List (List Splice.Piece)
  | [] => [[]]
  | r::rs => (options r).flatMap fun a => (all rs).map (a::·)

def check (name : String) (source out : Bytes) : IO Unit := do
  let suffix : Bytes := [99,3]
  let input := source++suffix
  let k := out.length
  let some (rs,_) := Variant.collect .complete k input | throw <| IO.userError "parse"
  let some (raw,msg,tail) := verify .complete 1 [] k input | throw <| IO.userError "convert"
  let old := readStream .complete 1 [] k input
  let candidates := all rs
  let mut best := 8*raw.length+1
  let mut size := raw.length+1
  for ps in candidates do
    best := min best (Splice.encode 0 ps).length
    size := min size (write ps).length
  unless raw == lower rs && size == raw.length && best == (Splice.encode 0 (solve 0 rs)).length &&
      (old.isNone || raw.length ≤ source.length) && tail == suffix && msg == out &&
      readStream .complete 1 [] k (raw++suffix) == some (out,suffix) &&
      convert .complete k input == some (raw,suffix) do
    throw <| IO.userError "mismatch"
  IO.println s!"{name},{out.length},{rs.length},{source.length},{raw.length},{best},{candidates.length},{old.isSome}"

def single (b : Dynamic.Books) (header : Bits) (n : Nat) :=
  let seed := fixedBlock false [.lit 200]
  let payload := (List.replicate n (alternate b 1)).flatten
  pack (seed++[true,false,true]++header++payload++emit b.ll b.dd none)

end DBridgeStudy

def main : IO Unit := do
  IO.println "book,output,records,source,target,min_bits,plans,strict"
  for (name,b) in Variant.Examples.books do
    let some header := Dynamic.write .complete b | throw <| IO.userError "header"
    for wide in [false,true] do
      if !wide && ordinary b == 0 then continue
      for alias in [false,true] do
        for n in [1:9] do
          let (raw,_) := Variant.Examples.stream b header n wide alias
          DBridgeStudy.check (name++"-aligned") raw (Variant.Examples.output n)
    for n in [1,2,4,8,16,32,64,128,256,512] do
      DBridgeStudy.check name (DBridgeStudy.single b header n) (List.replicate (1+258*n) 200)
