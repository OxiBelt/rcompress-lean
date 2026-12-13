import Checks.Common

namespace Checks
open RCompress Brotli Rolling

def rotatingCase (std : Standard) (src : Sources) (ext : Bool) (xs : Bytes) (cap : Nat) :
    IO Nat := do
  let want := Brotli.decode std.context src ext cap xs
  let mut cases := 0
  for i in [:xs.length+1] do
    for j in [i:xs.length+1] do
      let parts := [xs.take i,[],(xs.drop i).take (j-i),xs.drop j]
      let mut current := start std.context src ext
      let mut reference := Resume.start std.context src ext
      let mut data : LZ.Buffer := #[]
      for p in parts do
        let ready := current.feed cap p
        reference := Resume.fastFeed reference cap p
        for count in [0,1,2,5] do
          verify "preview" (ready.preview count == reference.release data.size count)
        data := data++ready.out
        current := ready.drain
        verify "checkpoint" (current.suffix == reference.suffix &&
          current.state.demand == reference.stage.demand && current.state.rank == reference.stage.rank &&
          current.out.isEmpty && data == reference.stage.buffer &&
          current.state.stored.tape.base.retained == LZ.retain current.state.window data.toList &&
          current.state.stored.tape.base.cells.size == min current.state.window data.size)
      let result := if current.finish then some data.toList else none
      verify "final" (result == want)
      cases := cases+1
  return cases

def rollingSplits : IO Unit := do
  let some std := standard | throw <| IO.userError "builtins"
  let plain := ordinary std
  let mut cases := 0
  let wire := Experiments.Interrupt.five
  for x in [wire,wire.dropLast,wire++[0],[],[0,0,0],store [9,7,6],
      Encode.Late.bytes true 5,Encode.Surprise.savedBits] do
    for bound in [0,4,5,60] do
      cases := cases+(← rotatingCase std plain false x bound)
  let src := Experiments.SharedVectors.custom.compile std
  for (n,d) in [(6,1),(6,2),(4,3),(4,5),(4,9),(4,11)] do
    cases := cases+(← rotatingCase std src true (Shared.One.emit n d 4) n)
  for n in [10,16,24,25,31,32,48,62] do
    let bytes := Shared.windowStore ⟨n,true⟩ [61,62,63,64,65]
    for ext in [true,false] do
      cases := cases+(← rotatingCase std plain ext bytes 5)
  let prefixFile := Shared.File.mk [120,121] {}
  cases := cases+(← rotatingCase std (prefixFile.compile std) true (Experiments.SharedVectors.cross 5) 7)
  IO.println s!"Brotli rolling state, checkpoints and output for {cases} partitions passed"

end Checks
