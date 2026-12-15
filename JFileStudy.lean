import RCompress.Formats.Container.PackedArchive

open RCompress RCompress.Container RCompress.Container.Stream Wire.Varint.Stream.Terminal

namespace JFileStudy

def frame (p : Profile) (early : Bool) (w r d : Nat) : Bytes :=
  let flags := p.convention.encode true
  let content := (Store.piece [1,2,3]).put
  let body := expand w content.length ++ content
  let index (ptr : Nat) :=
    let head := expand r content.length ++ [2,0,0]
    let dir := Piece.put (.directory ⟨0,[⟨ptr,head⟩]⟩)
    expand d dir.length ++ dir
  let suffix := if early then
      index (5+(index 5).length) ++ body ++ Chunk.put (.footer ⟨0,5⟩)
    else
      body ++ index 5 ++ Chunk.put (.footer ⟨0,5+body.length⟩)
  Frame.signature ++ [flags] ++ suffix

def test (s : Brotli.Standard) (convention : Convention) (early : Bool) (w d : Nat) : IO Unit := do
  let p : Policy := {profile := ⟨convention,false⟩}
  let mut valid := 0
  let mut cuts := 0
  let mut oldRejected := 0
  let mut earlyRejected := 0
  for r in [1:10] do
    let xs := frame p.profile early w r d
    let reference := extract p s 3 xs
    unless reference.isSome == (w == r) do throw <| IO.userError "echo"
    if reference.isSome then valid := valid+1
    let finished := Extraction.decode p s 3 full [xs]
    for i in [:xs.length+1] do
      let chunks := [[],xs.take i,[],xs.drop i]
      let fresh := Packed.decode true p s 3 full chunks
      let plain := Packed.decode false p s 3 full chunks
      unless fresh == finished && plain == finished && fresh.map Prod.fst == reference do
        throw <| IO.userError "whole"
      let cap := i%24
      let ptr := xs.take i
      let old := ((Packed.driver false p s 3 cap).offer (.header Frame.signature) ptr).isSome
      let guarded := ((Packed.driver true p s 3 cap).offer (.header Frame.signature) ptr).isSome
      unless old == ((Fused.driver p s 3 cap).offer (.header Frame.signature) ptr).isSome &&
          guarded == ((Forecast.driver p s 3 cap).offer (.header Frame.signature) ptr).isSome do
        throw <| IO.userError "prefix"
      if !old then oldRejected := oldRejected+1
      if !guarded && old then earlyRejected := earlyRejected+1
      cuts := cuts+1
    unless (Packed.decode false p s 2 full [xs]).isNone do throw <| IO.userError "credit"
  IO.println s!"{convention == .ordering},{early},{w},{d},{valid},9,{cuts},{oldRejected},{earlyRejected}"

end JFileStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,early,actual_width,dir_width,accepted,tried,cuts,rejected_prefix,extra_refusal"
  for c in [Convention.main,.ordering] do
    for early in [true,false] do
      for w in [1:10] do
        for d in [1,9] do JFileStudy.test std c early w d
