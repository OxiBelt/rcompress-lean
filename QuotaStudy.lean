import RCompress.Pipeline.MicroInterface
import RCompress.Cost.QuotaSpace
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.InsertBlock
import RCompress.Formats.Shared.Backfill
import RCompress.Experiments.Interrupt

open RCompress Wire Brotli Brotli.Rolling

namespace QuotaStudy

structure Point where
  quota : Nat
  offered : Nat := 0
  written : Nat := 0
  bytes : Nat := 0
  maxWrite : Nat := 0
  maxArray : Nat := 0
  deferred : Nat := 0
  refresh : Nat := 0
  start : Nat := 0
  ring : Nat := 0

def dominates (x y : Point) :=
  x.written ≤ y.written && x.maxWrite ≤ y.maxWrite && x.maxArray ≤ y.maxArray &&
    x.refresh ≤ y.refresh && x.start ≤ y.start &&
      (x.written < y.written || x.maxWrite < y.maxWrite || x.maxArray < y.maxArray ||
        x.refresh < y.refresh || x.start < y.start)

def take (src : LZ.Buffer) (seen : Point) (input w : Nat) (data : Bundle) : IO Point := do
  let mut off := 0
  let mut maxWrite := seen.maxWrite
  let mut count := 0
  let q := seen.quota
  unless data.size < q+16777216 do throw <| IO.userError "bundle bound"
  while off < data.size do
    let piece := data.pull off q
    let start := seen.bytes+off
    unless piece.size == min q (data.size-off) &&
        piece == src.extract start (start+piece.size) do throw <| IO.userError "slice"
    off := off+piece.size
    maxWrite := max maxWrite piece.size
    count := count+1
  unless count == Quota.calls q data.size do throw <| IO.userError "writes"
  let (deferred,delta) := match data.tail with
    | .cycle a n => (n,traffic a.history.base.cells.size w a.period n)
    | .plain _ => (0,0)
  let first := if seen.start == 0 && count > 0 then input else seen.start
  return ⟨q,seen.offered+(decide (count > 0)).toNat,seen.written+count,seen.bytes+off,
    maxWrite,max seen.maxArray data.first.size,seen.deferred+deferred,seen.refresh+delta,first,seen.ring⟩

def observe (ctx : ContextTables) (src : Sources) (ext : Bool)
    (width q : Nat) (wire raw : LZ.Buffer) : IO Point := do
  let mut c := start ctx src ext
  let mut i := 0
  let mut stats : Point := {quota := q}
  let mut rx := 0
  while i < wire.size do
    let j := min wire.size (i+width)
    let part := (wire.extract i j).toList
    if Quota.bypass c part then
      let some endAt := c.interior raw.size part | throw <| IO.userError "bypass"
      stats ← take raw stats j endAt.state.window (Quota.plain endAt)
      c := endAt.drain
    else
      c := Quota.post c part
      repeat
        match Quota.pull raw.size q c with
        | .wait paused =>
          unless paused.out.size < q do throw <| IO.userError "pause cap"
          let some endAt := clip paused | throw <| IO.userError "clip"
          stats ← take raw stats j endAt.state.window (Quota.plain endAt)
          c := endAt.drain
          break
        | .output offer =>
          unless q ≤ offer.data.size do throw <| IO.userError "subquota bundle"
          let next := offer.resume
          stats ← take raw stats j next.state.window offer.data
          c := next
    let saved := c.state.stored.tape.base.cells.size
    unless saved == min c.state.window stats.bytes && c.state.stored.delivered == stats.bytes &&
        c.out.isEmpty do throw <| IO.userError "ring"
    stats := {stats with ring := saved}
    i := j
    rx := rx+1
  unless c.finish && stats.bytes == raw.size && raw.size ≤ q*stats.written &&
      (q+1)*stats.written ≤ 2*raw.size+rx*(q-1) do throw <| IO.userError "credit"
  return stats

def nodeWindow : Micro.Node → Nat
  | .outer u => u.window
  | .inner t _ => Rolling.capacity t.env

def literals (ctx : ContextTables) (src : Sources) (ext : Bool)
    (width q : Nat) (wire raw : LZ.Buffer) : IO Point := do
  let mut c := Micro.initial ctx src ext raw.size
  let mut i := 0
  let mut stats : Point := {quota := q}
  let mut rx := 0
  while i < wire.size do
    let j := min wire.size (i+width)
    c := Micro.beginPacket c (wire.extract i j).toList
    repeat
      match Micro.poll q c with
      | .failed => throw <| IO.userError "rejected"
      | .parked ready =>
        unless ready.node.out.size < q do throw <| IO.userError "parked count"
        stats ← take raw stats j (nodeWindow ready.node) (Micro.finalPart ready.node)
        c := ready.drain
        break
      | .deliver data next =>
        unless q ≤ data.size && data.first.size ≤ q do throw <| IO.userError "bundle bounds"
        let after := next ()
        stats ← take raw stats j (nodeWindow after.node) data
        c := after
    let saved := c.node.stored.tape.base.cells.size
    unless saved == min (nodeWindow c.node) stats.bytes && c.node.stored.delivered == stats.bytes &&
        c.node.out.isEmpty do throw <| IO.userError "ring"
    stats := {stats with ring := saved}
    i := j
    rx := rx+1
  unless c.eof && stats.bytes == raw.size && raw.size ≤ q*stats.written &&
      (q+1)*stats.written ≤ 2*raw.size+rx*(q-1) do throw <| IO.userError "write bound"
  return stats

def singleton (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for n in [1,64,65535,65536,65537,1048576,16777216] do
    let cmd := Uniform.fillCommand n
    let wire := Uniform.write false 65 n cmd 0 (tailOf cmd)
    IO.FS.writeBinFile (dir / s!"single-{n}.br") ⟨wire.toArray⟩
    IO.FS.writeBinFile (dir / s!"single-{n}.bin") ⟨Array.replicate n 65⟩
    IO.println s!"{n},{wire.length}"

def header := "file,quality,width,input,output,quota,bundles,writes,maxWrite,maxReadyArray,deferred,refresh,firstInput,ring,frontier"

def report (micro : Bool) (name quality : String) (ctx : ContextTables) (src : Sources)
    (ext : Bool) (wire raw : LZ.Buffer) (width : Nat) (quotas : List Nat) : IO Unit := do
  let mut pool := #[]
  for q in quotas do pool := pool.push (← (if micro then literals else observe) ctx src ext width q wire raw)
  for x in pool do
    let front := !(pool.any (dominates · x))
    IO.println s!"{name},{quality},{width},{wire.size},{raw.size},{x.quota},{x.offered},{x.written},{x.maxWrite},{x.maxArray},{x.deferred},{x.refresh},{x.start},{x.ring},{front}"

def file (micro : Bool) (path : String) (std : Standard) : IO Unit := do
  let raw := (← IO.FS.readBinFile path).data
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println header
  for q in [0,4,6,11] do
    let wire := (← IO.FS.readBinFile s!"{path}.{q}.br").data
    report micro name (toString q) std.context (ordinary std) false wire raw 4096 [256,4096,65536]

def stress (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "seed.dict") "ABCD".toUTF8
  for n in [4095,4096,4097,1048576,16777216] do
    let coded := Shared.One.emit n 4 n
    IO.FS.writeBinFile (dir / s!"period-{n}.br") ⟨coded.toArray⟩
    let mut expect := ByteArray.emptyWithCapacity n
    for i in [:n] do expect := expect.push (UInt8.ofNat (i%4+65))
    IO.FS.writeBinFile (dir / s!"period-{n}.bin") expect
    IO.println s!"{n},{coded.length}"

def samples (micro : Bool) (std : Standard) : IO Unit := do
  let quotas := [64,4096,65536,1048577]
  IO.println header
  let dict := #[65,66,67,68]
  let source := {ordinary std with lz := dict}
  let block := Shared.One.emit 1048576 4 1048576
  let output := (Array.range 1048576).map (fun i => UInt8.ofNat (i%4+65))
  report micro "one-copy" "external" std.context source true block.toArray output 7 quotas
  let old := (List.range 1008).map (fun i => UInt8.ofNat (i*19))
  let w := Window.mk 10 false
  for n in [1009*512,1009*512+1,1009*512-1] do
    let stream := Link.bits w old 1 n
    let raw := Link.result w dict old 1 n
    report micro s!"history-{n}" "external" std.context source true stream.toArray raw.toArray 256 quotas
  let data := List.replicate 65536 (65 : UInt8)
  let literal := Write.write (.singleton 256 65) data
  report micro "insertion" "coded" std.context source true literal.toArray data.toArray 256 quotas
  report micro "insertion" "stored" std.context source true (store data).toArray data.toArray 4096 quotas

end QuotaStudy

def main (args : List String) : IO Unit := do
  let some std := standard | throw <| IO.userError "standard data"
  match args with
  | ["--stress",dir] => QuotaStudy.stress dir
  | ["--single",dir] => QuotaStudy.singleton dir
  | ["--samples"] => QuotaStudy.samples false std
  | ["--literal-samples"] => QuotaStudy.samples true std
  | ["--literal",path] => QuotaStudy.file true path std
  | [path] => QuotaStudy.file false path std
  | _ => throw <| IO.userError "QuotaStudy --samples | --literal-samples | --stress DIR | --single DIR | [--literal] CORPUS_FILE"
