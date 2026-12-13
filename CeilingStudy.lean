import RCompress.Cost.NarrowPeak
import RCompress.Formats.Brotli.NarrowProfile
import RCompress.Experiments.TallWire
import RCompress.Experiments.PeakStream
import RCompress.Pipeline.MicroInterface
open RCompress Wire Brotli

namespace CeilingStudy
open Limit

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let save (name : String) (wire out : Bytes) := do
    IO.FS.writeBinFile (dir / (name++".br")) ⟨wire.toArray⟩
    IO.FS.writeBinFile (dir / (name++".bin")) ⟨out.toArray⟩
    IO.println s!"{name},{wire.length},{out.length}"
    (← IO.getStdout).flush
  for post in List.finRange 4 do
    for direct in List.finRange 16 do
      save s!"books-{post.val}-{direct.val}" (Peak.wire ⟨post,direct⟩) [0]
  save "ordinary-max" (Peak.packed (Peak.widest false)) Peak.source
  save "extended-544" (Peak.packed Peak.narrow) Peak.source
  save "extended-545" (Peak.packed Peak.beyond) Peak.source
  save "extended-max" (Peak.packed (Peak.widest true)) Peak.source

/-- Enumerate all complete auxiliary descriptions by accumulating
    counts for prefixes with equal remaining space and consumed bits.
    Stop each prefix when the space is exhausted. -/
def histogram (slots : Nat) : Array Nat := Id.run do
  let widths := #[2,4,3,2,2,4]
  let units := #[0,16,8,4,2,1]
  let mut accepted := Array.replicate 73 0
  let mut row := (Array.replicate (33*73) 0).setIfInBounds 0 1
  for _ in [:slots] do
    let mut next := Array.replicate (33*73) 0
    for mass in [:32] do
      for bits in [:73] do
        let n := row[mass*73+bits]!
        if n == 0 then continue
        for i in [:6] do
          let after := mass+units[i]!
          let endAt := bits+widths[i]!
          if after == 32 then accepted := accepted.modify endAt (·+n)
          else if after < 32 then next := next.modify (after*73+endAt) (·+n)
    row := next
  return accepted

def oracle (std : Standard) : IO Unit := do
  let mut total := 0
  let mut winners := 0
  for skip in [0,2,3] do
    let accepted := histogram (18-skip)
    unless accepted[71]! == 0 && accepted[72]! == 0 do throw <| IO.userError "field bound"
    total := total + accepted.toList.sum
    winners := winners + accepted[70]!
  unless total == 28105529494 && winners == 442 do throw <| IO.userError "auxiliary count"
  let mut cuts := 0
  for p in List.finRange 4 do
    for i in List.finRange 16 do
      let m := Encode.Config.mk p i
      let wire := Peak.wire m
      let expected := (5059+5*m.params.alphabet)/8
      unless wire.length == expected && decompress std 1 wire == some [0] &&
          decompress std 0 wire == none && decompress std 1 wire.dropLast == none do
        throw <| IO.userError "one-byte stress"
      for step in [1,wire.length/2,wire.length-1] do
        let parts := [wire.take step,wire.drop step]
        unless Micro.run std.context (ordinary std) false 1 1 parts == some [0] do
          throw <| IO.userError "one byte fragmented"
        cuts := cuts+1
  IO.println s!"{total} regular auxiliary words, {winners} at 70 bits, {cuts} two-piece maximum-book streams"

def parse (std : Standard) (trial : Peak.Design) : IO Unit := do
  let src := ordinary std
  let flag := trial.large
  let wire := Peak.packed trial
  let expect := Peak.source
  let bytes := expect.length
  let cap := if flag then 544 else 520
  let small := trial.used ≤ cap
  let header := Peak.headerBits trial
  unless header.length == budget trial.used && decode std.context src flag bytes wire == some expect do
    throw <| IO.userError "unpacked output"
  unless decode std.context src flag (bytes-1) wire == none &&
      decode std.context src flag bytes wire.dropLast == none do throw <| IO.userError "acceptance"
  let incomplete := (coding flag).run header.dropLast
  unless incomplete.isNone && ((coding flag).run (header++[true,false])).map Prod.snd == some [true,false] do
    throw <| IO.userError "bit cut"
  let narrow := Narrow.decode std.context src flag bytes wire
  unless narrow == (if small then some expect else none) do throw <| IO.userError "profile"
  let lead := wire.length/2
  unless Micro.run std.context src flag bytes 512 [wire.take lead,[],wire.drop lead] == some expect do
    throw <| IO.userError "resumption"
  IO.println s!"{flag},{trial.used},{header.length},{(Peak.encoded trial).length},{wire.length},{bytes},{decide small}"
  (← IO.getStdout).flush

end CeilingStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--vectors",dir] => CeilingStudy.vectors dir
  | ["--oracle"] =>
    let some std := standard | throw <| IO.userError "standard"
    CeilingStudy.oracle std
  | ["--parse"] =>
    let some std := standard | throw <| IO.userError "standard"
    IO.println "extended,activeLimit,headerBits,bodyBits,wireBytes,outputBytes,narrow"
    for trial in [Limit.Peak.widest false,Limit.Peak.narrow,Limit.Peak.beyond,Limit.Peak.widest true] do
      CeilingStudy.parse std trial
  | _ => throw <| IO.userError "CeilingStudy --vectors DIR | --parse | --oracle"
