import RCompress.Formats.Container.PeakOrder

open RCompress RCompress.Container RCompress.Container.Stream Pressure
namespace KOrderStudy

def visits (p : Profile) (f : Frame) (maxCost n w : Nat) : Bool := Id.run do
  let mut z := LayoutState.start p f.flags
  for a in f.entries do
    let c := a.chunk
    if z.pending.volume == maxCost && c.payloadSize == n &&
        c.lengthField.length == w && extra c == 0 then return true
    z := z.step p a
  return false

def test (s : Brotli.Standard) (rows width : Nat) (front : Bool) : IO Unit := do
  let start := (List.replicate rows (Store.piece [])).flatMap Chunk.put
  let index (base : Nat) :=
    let entries := (List.range rows).map fun i => Entry.mk (base+4*i) [3,2,0,0]
    let body := (Piece.directory ⟨0,entries⟩).put
    Wire.Varint.Stream.Terminal.expand width body.length ++ body
  let data := if front then index (5+(index 5).length) ++ start else start ++ index 5
  let tail := Chunk.put (.footer ⟨0,if front then 5 else 5+start.length⟩)
  let wire := Frame.signature ++ [4] ++ data ++ tail
  let some f := Frame.parse wire | throw <| IO.userError "frame"
  let n := (f.chunks.map Chunk.payloadSize).foldl max 0
  let some answer := Extraction.decode {} s 0 n [wire] | throw <| IO.userError "execution"
  let a := frameBill .pocket {} f
  let b := frameBill .fixed {} f
  let c := frameBill .stream {} f
  let perfect := visits {} f c n width
  unless a ≤ b+width && b ≤ c+(n-1) && c ≤ b && b ≤ a &&
      perfect == (a == c+(n-1)+width) && perfect == (!front) &&
      Packed.decode true {} s 0 n [wire] == some answer do
    throw <| IO.userError "extremum"
  IO.println s!"{rows},{width},{front},{n},{a},{b},{c},{a-c},{perfect}"

end KOrderStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "rows,width,before,cap,old,fixed,packed,gain,joint_max"
  for m in [1,2,3,5,8,10] do
    for w in [1:10] do
      for front in [true,false] do KOrderStudy.test s m w front
