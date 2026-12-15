import RCompress.Formats.Container.PackedDispatch

open RCompress RCompress.Container RCompress.Container.Stream
open Wire.Varint.Stream (Result)
namespace JPackedStudy

abbrev View := Nat × Nat × Result

def raw : Fused.State → View
  | .boundary q => (1,q.1,0,[])
  | .length _ r => (2,r.toNat,0,[])
  | .body _ _ _ f t => (3,t.more,f)
  | .invalid => (4,0,0,[])

def compact : Packed.State → View
  | .boundary q => (1,q.1,0,[])
  | .length _ r => (2,r.toNat,0,[])
  | .body _ _ _ f t => (3,t.more,Wire.Varint.Stream.Terminal.read f)
  | .invalid => (4,0,0,[])

def check (std : Brotli.Standard) (w : Nat) (tag : String) (v : Piece) (limit : Bool) : IO Unit := do
  let s := Extraction.driver {} std 20000
  let some z := s.beginFrame 4 | throw <| IO.userError "flags"
  let content := v.put
  let n := content.length
  if n ≥ 128^w then return
  let field := Wire.Varint.Stream.Terminal.expand w n
  let bytes := field++content
  let cap := if limit then n-1 else n
  let mut left := some (Fused.State.boundary (5,z))
  let mut right := some (Packed.State.boundary (5,z))
  let mut body := 0
  let mut hold := 0
  let mut header := 0
  for b in bytes do
    left := left.bind (fun x => Fused.step {} std 20000 cap x b)
    right := right.bind (fun x => Packed.step {} std 20000 cap x b)
    unless left.map raw == right.map compact do throw <| IO.userError "different states"
    if let some x := right then
      let (k,_,pair) := compact x
      if k == 2 then header := header+1
      if k == 3 then
        unless pair == (n,field) do throw <| IO.userError "spelling"
        body := body+1
        hold := hold+pair.2.length
  unless header == w-1 && body == (if n ≤ cap then n else 0) && hold == body*w do
    throw <| IO.userError "occupancy"
  IO.println s!"{tag},{w},{n},{cap},{header},{body},{hold},{right.isSome}"

end JPackedStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let cases : List (String × Piece) :=
    [("empty",.padding 0),("zero",.padding 9),("long",.padding 211),
     ("ordinary",Store.piece [4,5,6]),("dir",.directory ⟨0,[]⟩),
     ("future",.directory ⟨0,[⟨123,[3,0,0,0]⟩]⟩)]
  IO.println "kind,width,body_len,cap,waiting_length,waiting_body,active_length_byte_cuts,alive"
  for w in [1:10] do
    for (label,v) in cases do
      for tight in [false,true] do JPackedStudy.check std w label v tight
