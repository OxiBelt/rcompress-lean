import RCompress.Spec.EchoCut
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Stream
import RCompress.Experiments.Interrupt
import RCompress.Experiments.Shared

open RCompress Wire LZ Brotli Brotli.Rolling

namespace RollingStudy

structure Point where
  width : Nat
  calls : Nat := 0
  first : Nat := 0
  maxInput : Nat := 0
  peak : Nat := 0
  repeated : Nat := 0
  ring : Nat := 0
  endBits : Nat := 0

def dominates (x y : Point) :=
  x.calls ≤ y.calls && x.first ≤ y.first && x.maxInput ≤ y.maxInput &&
    x.peak ≤ y.peak && x.repeated ≤ y.repeated &&
    (x.calls < y.calls || x.first < y.first || x.maxInput < y.maxInput ||
      x.peak < y.peak || x.repeated < y.repeated)

def observe (ctx : ContextTables) (src : Sources) (ext : Bool)
    (width : Nat) (wire raw : Buffer) : IO Point := do
  let mut c := start ctx src ext
  let mut i := 0
  let mut sent := 0
  let mut stats := Point.mk width 0 0 0 0 0 0 0
  while i < wire.size do
    let j := min wire.size (i+width)
    let n := c.suffix.length
    let next := c.feed raw.size (wire.extract i j).toList
    unless next.out == raw.extract sent (sent+next.out.size) do throw <| IO.userError "wrong slice"
    sent := sent + next.out.size
    let delivered := if stats.first == 0 && sent > 0 then j else stats.first
    let input := n + 8*(j-i)
    let rx := next.out.size
    c := next.drain
    let saved := c.state.stored.tape.base.cells.size
    unless saved == min c.state.window sent && c.state.stored.delivered == sent &&
        c.out.isEmpty do throw <| IO.userError "ring"
    stats := ⟨width,stats.calls+1,delivered,max stats.maxInput input,max stats.peak rx,
      stats.repeated+n,saved,c.suffix.length⟩
    i := j
  unless c.finish && sent == raw.size do throw <| IO.userError "unfinished"
  return stats

def header := "file,quality,input,output,width,calls,firstInput,maxOfferedBits,peakOut,reofferedBits,finalRing,endBits,frontier"

def report (file quality : String) (ctx : ContextTables) (src : Sources)
    (ext : Bool) (widths : List Nat) (wire raw : Buffer) : IO Unit := do
  let mut points := #[]
  for width in widths do
    points := points.push (← observe ctx src ext width wire raw)
  for x in points do
    let active := !(points.any (dominates · x))
    IO.println s!"{file},{quality},{wire.size},{raw.size},{x.width},{x.calls},{x.first},{x.maxInput},{x.peak},{x.repeated},{x.ring},{x.endBits},{active}"

def file (path : String) (std : Standard) : IO Unit := do
  let raw := (← IO.FS.readBinFile path).data
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println header
  for q in [0,4,6,11] do
    let wire := (← IO.FS.readBinFile s!"{path}.{q}.br").data
    report name (toString q) std.context (ordinary std) false [64,512,4096,16384] wire raw

def samples (std : Standard) : IO Unit := do
  IO.println header
  let lengths := [1,7,32,512,4096]
  let a := (List.range 2048).map (fun i => UInt8.ofNat (i*11+i/7))
  let stored := store a
  report "stored" "raw" std.context (ordinary std) false lengths stored.toArray a.toArray
  let b := Experiments.Interrupt.five
  report "two-literals" "fixed" std.context (ordinary std) false lengths b.toArray "ABABA".toUTF8.data
  let d := [65,66,67,68]
  let src := {ordinary std with lz := d.toArray}
  let block := Shared.One.emit 1048576 4 1048576
  let output := (Array.range 1048576).map (fun i => UInt8.ofNat (i%4+65))
  report "one-copy" "external" std.context src true [1,7,32] block.toArray output
  let w : Window := ⟨10,true⟩
  report "small-window" "raw" std.context src true lengths (Shared.windowStore w a).toArray a.toArray

def echoes (dir : System.FilePath) (std : Standard) : IO Unit := do
  IO.FS.createDirAll dir
  for (bits,n) in [(10,2),(10,1008),(11,2032),(13,4096),(16,65520),
      (17,65536),(17,65537),(17,131056),(18,262128)] do
    let w := Window.mk bits false
    let xs := (List.range n).map fun i => UInt8.ofNat (37*i+i/7+i/501)
    let front := Echo.begin w xs
    let tail := Echo.again n
    let first := (start std.context (ordinary std) false).feed (n+n) front
    let next := first.drain
    let last := next.feed (n+n) tail
    unless first.out.toList == xs && first.suffix.isEmpty && next.state.stored.tape.base.cells.size == n &&
      last.out.toList == xs && last.finish do throw <| IO.userError "history cut"
    IO.FS.writeBinFile (dir / s!"echo-{n}.br") ⟨(front++tail).toArray⟩
    IO.FS.writeBinFile (dir / s!"echo-{n}.bin") ⟨(xs++xs).toArray⟩
    IO.println s!"{bits},{n},{front.length},{tail.length}"

def dictionaries (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "custom.dict") ⟨Experiments.SharedVectors.custom.put.toArray⟩
  for (id,text) in [(1,"(ijkl)"),(2,"(mnop)"),(3,"jjkl"),(5,"hijk"),(9,"abcd"),(11,"time")] do
    IO.FS.writeBinFile (dir / s!"choice-{id}.br") ⟨(Shared.One.emit text.length id 4).toArray⟩
    IO.FS.writeBinFile (dir / s!"choice-{id}.bin") text.toUTF8

end RollingStudy

def main (args : List String) : IO Unit := do
  let some std := standard | throw <| IO.userError "standard data"
  match args with
  | ["--samples"] => RollingStudy.samples std
  | ["--vectors",dir] => RollingStudy.echoes dir std
  | ["--dict",dir] => RollingStudy.dictionaries dir
  | [path] => RollingStudy.file path std
  | _ => throw <| IO.userError "RollingStudy --samples | --vectors DIR | --dict DIR | CORPUS_FILE"
