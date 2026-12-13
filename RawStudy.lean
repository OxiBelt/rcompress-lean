import RCompress.Cost.RawSpace
import RCompress.Pipeline.MicroStream
import RCompress.Formats.Brotli.MetadataEcho
import RCompress.Formats.Brotli.Builtin
import RCompress.Experiments.Interrupt

open RCompress Wire Brotli

namespace RawStudy
open Rolling

def generateBytes (n : Nat) := (List.range n).map fun i => UInt8.ofNat (i*11+i/7)

def seed := "ABCD".toUTF8.toList
def testWindow : Window := ⟨10,false⟩

def describe (n r : Nat) := Meta.emit testWindow seed 120 (generateBytes n) (generateBytes r)
def decoded := seed ++ LZ.periodic seed 4 120

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for n in [0,1,2,255,256,257,65535,65536,65537] do
    for ending in [false,true] do
      let wire := if ending then describe 0 n else describe n 0
      let name := s!"{n}-{ending}"
      IO.FS.writeBinFile (dir / (name++".br")) ⟨wire.toArray⟩
      IO.FS.writeBinFile (dir / (name++".bin")) ⟨decoded.toArray⟩
  IO.println "18 metadata boundaries"

def oracle (std : Standard) : IO Unit := do
  let src := ordinary std
  let mut tested := 0
  let mut accepted := 0
  let mut provisional := 0
  let mut rejected := 0
  for original in [store [],store [1,2,3,4,5],describe 0 0,describe 1 1,describe 5 3,
      Experiments.Interrupt.five] do
    let flips := (List.range (8*original.length)).map fun i =>
      original.modify (i/8) fun x => x ^^^ (1 <<< (UInt8.ofNat (i%8)))
    for altered in [original,original.dropLast,original++[0]] ++ flips do
      for cap in [0,5,124] do
        let want := decode std.context src false cap altered
        let cuts := if original == altered then List.range (altered.length+1) else [0,1,3,altered.length/2]
        for i in cuts do
          let parts := [altered.take i,[],altered.drop i]
          let done := parts.foldl (eagerSend cap) (some ⟨#[],start std.context src false⟩)
          let also := Micro.run std.context src false cap (i%7+1) parts
          unless finalRaw done == want && also == want do throw <| IO.userError s!"split {i}"
          if want.isSome then accepted := accepted+1
          if done.isNone then rejected := rejected+1
          if let some x := done then
            if want.isNone && !x.sent.isEmpty then provisional := provisional+1
          tested := tested+1
  IO.println s!"{tested} partitions, {accepted} decoded, {rejected} alignment errors, {provisional} provisional failures"

structure Point where
  eager : Bool
  width : Nat
  calls : Nat
  first : Nat
  peak : Nat
  pending : Nat
  repeated : Nat
  bypass : Nat
  drains : Nat

def dominates (a b : Point) :=
  a.calls ≤ b.calls && a.first ≤ b.first && a.peak ≤ b.peak && a.pending ≤ b.pending &&
    a.repeated ≤ b.repeated && a.drains ≤ b.drains &&
    (a.calls < b.calls || a.first < b.first || a.peak < b.peak || a.pending < b.pending ||
      a.repeated < b.repeated || a.drains < b.drains)

def measure (std : Standard) (eager : Bool) (wire plain : LZ.Buffer) (width : Nat) : IO Point := do
  let mut state := start std.context (ordinary std) false
  let mut now := Point.mk eager width 0 0 0 0 0 0 0
  let mut sent := 0
  let mut pos := 0
  while pos < wire.size do
    let last := min wire.size (pos+width)
    let chunk := wire.extract pos last
    let early := if eager && aligned state.state && state.suffix.isEmpty then
        min chunk.size (left state.state)
      else 0
    let some c := (if eager then state.eager plain.size chunk.toList
        else some (state.feed plain.size chunk.toList)) | throw <| IO.userError "rejected"
    let size := c.out.size
    unless c.out == plain.extract sent (sent+size) do throw <| IO.userError "output"
    if eager && aligned c.state && !c.suffix.isEmpty then throw <| IO.userError "retention"
    let first := if sent == 0 && size > 0 then last else now.first
    now := ⟨eager,width,now.calls+1,first,max now.peak size,max now.pending c.suffix.length,
      now.repeated+state.suffix.length,now.bypass+early,now.drains+(decide (size > 0)).toNat⟩
    state := c.drain
    sent := sent+size
    pos := last
  unless state.finish && sent == plain.size do throw <| IO.userError "final"
  return now

def study (std : Standard) : IO Unit := do
  IO.println "kind,n,wireBytes,outputBytes,eager,width,calls,firstInput,maxOut,maxUnread,reofferedBits,bypassBytes,writes,frontier"
  for n in [1,256,257,1024,2048] do
    let raw := generateBytes n
    for (kind,wire,out) in [("raw",store raw,raw),("skip",describe n n,decoded)] do
      let mut points := #[]
      for width in [1,7,32,512,4096] do
        for eager in [false,true] do
          points := points.push (← measure std eager wire.toArray out.toArray width)
      for a in points do
        let front := !(points.any (dominates · a))
        IO.println s!"{kind},{n},{wire.length},{out.length},{a.eager},{a.width},{a.calls},{a.first},{a.peak},{a.pending},{a.repeated},{a.bypass},{a.drains},{front}"

end RawStudy

def main (args : List String) : IO Unit := do
  let some std := standard | throw <| IO.userError "dictionary"
  match args with
  | ["--oracle"] => RawStudy.oracle std
  | ["--vectors",dir] => RawStudy.vectors dir
  | ["--study"] => RawStudy.study std
  | _ => throw <| IO.userError "RawStudy --oracle | --study | --vectors DIR"
