import RCompress.Cost.ScanBudget
import RCompress.Experiments.HeadTrace
import RCompress.Experiments.TallWire

open RCompress Wire Brotli

namespace CheckpointStudy
open Micro Micro.Split Limit.Peak

def checked (std : Standard) (shared : Bool) (k q w : Nat) (parts : List Bytes) : IO Unit := do
  let src := ordinary std
  let bytes := parts.flatten
  let initial := some (Client.mk (k := k) #[] (Split.initial std.context src shared k))
  let expected := decode std.context src shared k bytes
  let actual := Split.run std.context src shared k w q parts
  let work := Split.sum w q initial parts
  unless work.calls ≤ work.allowance && actual == expected && Split.total w q initial parts ≤ 8*bytes.length do
    throw <| IO.userError "stream or retry bound"

def oracle (std : Standard) : IO Unit := do
  for shared in [false,true] do
    for x in [:256] do
      for y in [:256] do
        checked std shared 4 1 24 [[UInt8.ofNat x],[],[UInt8.ofNat y]]
  let mut checks := 0
  let mut legal := 0
  for p in List.finRange 4 do
    for i in List.finRange 16 do
      let wire := Limit.Peak.wire ⟨p,i⟩
      let flip := wire.modify (wire.length/2) (· ^^^ 32)
      let piece := wire.length/3
      for bytes in [wire,wire.dropLast,wire++[0],flip] do
        let parts := [[],bytes.take piece,(bytes.drop piece).take piece,[],bytes.drop (2*piece)]
        checked std false 1 1 24 parts
        checked std false 1 2 1352 parts
        checked std false 0 1 24 parts
        if (decompress std 1 bytes).isSome then legal := legal+1
        checks := checks+3
  IO.println s!"131072 tiny splits, {checks} mixed cases, {legal} legal at budget one"

structure Tally where
  packets : Nat := 0
  staged : Nat := 0
  starts : Nat := 0
  retryBits : Nat := 0
  maxBits : Nat := 0
  saved : Nat := 0
  maxHeader : Nat := 0
  savedHeader : Nat := 0
  firstBytes : Nat := 0
  attempts : Nat := 0
  allowance : Nat := 0

def inspect (std : Standard) (shared : Bool) (chunk w q : Nat)
    (wire raw : LZ.Buffer) : IO Tally := do
  let mut mode := Split.initial std.context (ordinary std) shared raw.size
  let mut offset := 0
  let mut pos := 0
  let mut tally : Tally := {}
  while pos < wire.size do
    let stop := min wire.size (pos+chunk)
    let batch := (wire.extract pos stop).toList
    let mut retryBits := 0
    let mut began := 0
    let mut extra := 0
    let mut reserve := 0
    if let .staged d := mode then
      extra := calls (Script.scan w d.program (d.bits++unpack batch) {})
    match dispatch w mode batch with
    | .fail => throw <| IO.userError "header"
    | .wait d => mode := .staged d
    | .active c =>
      let some done := Capped.collect q c #[] | throw <| IO.userError "pull"
      let some next := convert w done.current | throw <| IO.userError "conversion"
      if let .staged _ := next then
        let buy := bill w done.current
        extra := extra+buy.calls
        reserve := buy.allowance
        retryBits := done.current.suffix.length
        began := 1
      mode := next
      let endAt := offset+done.output.size
      unless done.output == raw.extract offset endAt do throw <| IO.userError "slice"
      offset := endAt
    let length := mode.unread.length
    let (stage,header) := match mode with
      | .plain _ => (0,0)
      | .staged _ => (1,length)
    let first := if tally.firstBytes == 0 && offset > 0 then stop else tally.firstBytes
    unless length ≤ Split.ceiling w && header < w && mode.node.out.isEmpty &&
        mode.node.stored.delivered == offset do throw <| IO.userError "boundary"
    tally := ⟨tally.packets+1,tally.staged+stage,tally.starts+began,tally.retryBits+retryBits,
      max tally.maxBits length,tally.saved+length,max tally.maxHeader header,tally.savedHeader+header,first,
      tally.attempts+extra,tally.allowance+reserve+stage⟩
    unless tally.attempts ≤ tally.allowance do throw <| IO.userError "calls"
    unless tally.retryBits + Split.ordinary mode ≤ 8*stop do throw <| IO.userError "credit"
    pos := stop
  unless final mode && offset == raw.size do throw <| IO.userError "final"
  return tally

def header :=
  "file,quality,shared,chunk,field,quota,wire,source,packets,headerPauses,firstAttempts,secondReadBits,maxSuffix,sumSuffix,maxHeader,sumHeader,firstOutputBy,stagedCalls,stagedCallBudget"

def line (name level : String) (shared : Bool) (chunk w q encoded raw : Nat) (a : Tally) :=
  s!"{name},{level},{shared},{chunk},{w},{q},{encoded},{raw},{a.packets},{a.staged},{a.starts},{a.retryBits},{a.maxBits},{a.saved},{a.maxHeader},{a.savedHeader},{a.firstBytes},{a.attempts},{a.allowance}"

def profiles (std : Standard) : IO Unit := do
  IO.println header
  for flag in [false,true] do
    let wire := (Offset.framed flag).toArray
    let raw := (Offset.expected flag).toArray
    for chunk in [1,4096,(Offset.lead flag).length/8,wire.size] do
      for w in (if chunk == 1 then [24] else [24,1432,5352]) do
        let a ← inspect std flag chunk w 17 wire raw
        IO.println (line "shifted" "max" flag chunk w 17 wire.size raw.size a)
        (← IO.getStdout).flush

def files (std : Standard) (file : String) : IO Unit := do
  let raw := (← IO.FS.readBinFile file).data
  IO.println header
  for level in ["0","4","6","11"] do
    let wire := (← IO.FS.readBinFile (file++"."++level++".br")).data
    for chunk in [1,4096] do
      let a ← inspect std false chunk 24 4096 wire raw
      IO.println (line file level false chunk 24 4096 wire.size raw.size a)

structure Point where
  row : String
  key : String
  packets : Nat
  joined : Nat
  peakJoin : Nat
  delay : Nat
  calls : Nat
  suffix : Nat

def dominates (a b : Point) :=
  a.key == b.key && a.packets ≤ b.packets && a.joined ≤ b.joined && a.peakJoin ≤ b.peakJoin &&
    a.delay ≤ b.delay && a.calls ≤ b.calls && a.suffix ≤ b.suffix &&
    (a.packets < b.packets || a.joined < b.joined || a.peakJoin < b.peakJoin ||
      a.delay < b.delay || a.calls < b.calls || a.suffix < b.suffix)

def rank (paths : List String) : IO Unit := do
  let mut pool : Array Point := #[]
  for path in paths do
    let lines := (← IO.FS.lines path).toList
    unless lines.head? == some header do throw <| IO.userError "unexpected header"
    for line in lines.drop 1 do
      let fields := line.splitOn ","
      unless fields.length == 19 && (fields[2]! == "true" || fields[2]! == "false") do
        throw <| IO.userError "bad row"
      let key := String.intercalate "," (fields.take 3) ++ "," ++ fields[5]!
      let large := fields[2]! == "true"
      let values := fields.toArray.map (fun x => x.toNat?.getD 0)
      unless (fields.drop 3).all (fun s => s.toNat?.isSome) do throw <| IO.userError "number"
      let chunk := values[3]!
      let w := values[4]!
      let bits := 8*values[6]!
      let starts := values[10]!
      let repeats := values[11]!
      let peak := values[12]!
      let saved := values[13]!
      unless w ≥ 24 && repeats ≤ bits && peak ≤ Split.ceiling w &&
          values[14]! < w && values[16]! ≤ values[6]! do throw <| IO.userError "limit"
      let calls := starts*(Staged.Choices.select large w).bill.total+values[9]!
      unless calls == values[18]! && values[17]! ≤ calls do throw <| IO.userError "policy bill"
      pool := pool.push ⟨line,key,values[8]!,bits+saved+repeats,min bits (8*chunk+peak),
        values[16]!,values[17]!,peak⟩
  IO.println (header++",budgetedBits,joinedPeakBound,frontier")
  for a in pool do
    let live := !pool.any (fun b => dominates b a)
    IO.println s!"{a.row},{a.joined},{a.peakJoin},{live}"

end CheckpointStudy

def main (args : List String) : IO Unit := do
  let some std := standard | throw <| IO.userError "tables"
  match args with
  | ["--oracle"] => CheckpointStudy.oracle std
  | ["--profiles"] => CheckpointStudy.profiles std
  | "--rank"::rest => CheckpointStudy.rank rest
  | [file] => CheckpointStudy.files std file
  | _ => throw <| IO.userError "CheckpointStudy --oracle | --profiles | --rank CSV... | FILE"
