import RCompress

/-! A bounded-chunk interoperability driver. Earlier output is provisional
    until the decoder exits successfully and confirms end of file. -/
open RCompress LZ Deflate

def failWith (code : UInt32) (message : String) : IO UInt32 := do
  IO.eprintln message
  return code

def reportFailure : Flow.Failure → IO UInt32
  | .syntaxError => failWith 2 "Invalid wire syntax."
  | .badHistory => failWith 3 "Unavailable match source."
  | .outputLimit => failWith 4 "Output limit reached."

def raw (inputSize : USize) (width budget : Nat) : IO UInt32 := do
  let source ← IO.getStdin
  let sink ← IO.getStdout
  let config : Streaming.Config := {width}
  let mut state := Streaming.start config [] budget
  repeat
    let bytes ← source.read inputSize
    if bytes.isEmpty then return ← failWith 5 "Incomplete stream or undecidable short prefix."
    match Streaming.feed config state bytes.toList with
    | .error why => return ← reportFailure why
    | .more out next =>
      if !out.isEmpty then
        sink.write ⟨out.toArray⟩
        sink.flush
      state := next
    | .done out _ tail =>
      if !tail.isEmpty || !(← source.read 1).isEmpty then return ← failWith 6 "Trailing bytes."
      sink.write ⟨out.toArray⟩
      sink.flush
      return 0
  return 1

def wrapperFailure : Envelope.Fault → IO UInt32
  | .header => failWith 7 "Invalid opening fields or missing preset."
  | .trailer => failWith 8 "Mismatched integrity trailer."
  | .data why => reportFailure why

def framed {σ : Type} (machine : Envelope.Processor σ) (initial : σ) (size : USize) :
    IO UInt32 := do
  let source ← IO.getStdin
  let sink ← IO.getStdout
  let mut state := initial
  repeat
    let bytes ← source.read size
    if bytes.isEmpty then return ← failWith 5 "Incomplete wrapped stream."
    match machine.feed state bytes.toList with
    | .error why => return ← wrapperFailure why
    | .more out next =>
      if !out.isEmpty then
        sink.write ⟨out.toArray⟩
        sink.flush
      state := next
    | .done out _ tail =>
      if !tail.isEmpty || !(← source.read 1).isEmpty then return ← failWith 6 "Trailing bytes."
      sink.write ⟨out.toArray⟩
      sink.flush
      return 0
  return 1

def members (size : USize) (budget : Nat) : IO UInt32 := do
  let source ← IO.getStdin
  let sink ← IO.getStdout
  let mut s := Gzip.Incremental.start budget
  repeat
    let bytes ← source.read size
    if bytes.isEmpty then
      if s.final then return 0
      return ← failWith 5 "Empty file or incomplete gzip member."
    match Gzip.Incremental.advance s bytes.toList with
    | .error why => return ← wrapperFailure why
    | .ok (out,next) =>
      if !out.isEmpty then
        sink.write ⟨out.toArray⟩
        sink.flush
      s := next
  return 1

def zstandard (policy : Zstd.Policy) (size : USize) (budget : Nat) : IO UInt32 := do
  let source ← IO.getStdin
  let sink ← IO.getStdout
  let p := Zstd.Incremental.machine policy
  let mut state := Zstd.Incremental.initial budget
  let mut pending : Bytes := []
  repeat
    if pending.isEmpty then
      let bytes ← source.read size
      if bytes.isEmpty then
        if p.atEnd state then return 0
        return ← failWith 5 "Empty file or incomplete Zstandard frame."
      pending := bytes.toList
    let some (s,out,r) := p.pull state pending
      | return ← failWith 9 "Invalid Zstandard frame, unavailable dictionary or policy limit."
    state := s
    pending := r
    unless out.isEmpty do
      sink.write ⟨out.toArray⟩
      sink.flush
  return 1

def zstdPipe (base : Zstd.Policy) (size : USize) (args : List String) : IO UInt32 := do
  let bad := failWith 1 "Expected OUTPUT_LIMIT [window MAX_WINDOW] [raw|formatted DICTIONARY]."
  let value::more := args | return ← bad
  let some limit := value.toNat? | return ← bad
  let (win,rest) ← match more with
    | "window"::w::xs => do
      let some cap := w.toNat? | return ← bad
      pure (cap,xs)
    | xs => pure (base.maxWindow,xs)
  let policy := {base with maxWindow := win}
  match rest with
  | [] => zstandard policy size limit
  | [kind,file] =>
    let bytes := (← IO.FS.readBinFile file).toList
    let dict ← match kind with
      | "raw" => pure (Zstd.rawDictionary bytes)
      | "formatted" => pure (Zstd.readDictionary base.rule bytes)
      | _ => return ← bad
    let some d := dict | return ← failWith 7 "Invalid Zstandard dictionary."
    zstandard {policy with dictionary := fun _ => some d} size limit
  | _ => bad

open Brotli.Rolling in
def sendPieces (data : Bundle) (size : Nat) : IO Unit := do
  let sink ← IO.getStdout
  let mut off := 0
  while off < data.size do
    let piece := data.pull off size
    sink.write ⟨piece⟩
    sink.flush
    off := off + piece.size

open Brotli.Rolling in
def limitedStep (limit quota : Nat) (old : Cursor) (xs : Bytes) : IO (Option Cursor) := do
  if Quota.bypass old xs then
    let some result := old.interior limit xs | return none
    sendPieces (Quota.plain result) quota
    return some result.drain
  let mut current := Quota.post old xs
  repeat
    match Quota.pull limit quota current with
    | .wait cursor =>
      let some result := clip cursor | return none
      sendPieces (Quota.plain result) quota
      return some result.drain
    | .output offer =>
      sendPieces offer.data quota
      current := offer.resume
  return none

open Brotli in
def microStep {limit : Nat} (quota : Nat) (first : Micro.Cursor limit) :
    IO (Option (Micro.Cursor limit)) := do
  let mut current := first
  repeat
    match Micro.Capped.poll quota current with
    | .failed => return none
    | .parked c =>
      sendPieces (Micro.finalPart c.node) quota
      return some c.drain
    | .deliver data next =>
      sendPieces data quota
      current := next ()
  return none

open Brotli in
def microPipe (std : Standard) (dict : Sources) (ext : Bool)
    (size : USize) (limit quota w : Nat) : IO UInt32 := do
  let source ← IO.getStdin
  let mut state := Micro.Split.initial std.context dict ext limit
  repeat
    let input ← source.read size
    if input.isEmpty then
      if Micro.Split.final state then return 0
      return ← failWith 9 "Incomplete or invalid Brotli stream, or output limit exceeded."
    match Micro.Split.dispatch w state input.toList with
    | .fail => return ← failWith 9 "Invalid Brotli coding header."
    | .wait d => state := .staged d
    | .active cursor =>
      let some next ← microStep quota cursor
        | return ← failWith 9 "Invalid Brotli payload."
      if w == 0 then state := .plain next
      else
        let some ready := Micro.Split.convert w next
          | return ← failWith 9 "Invalid Brotli coding header."
        state := ready
  return 1

def brotli (std : Brotli.Standard) (dict : Brotli.Sources) (ext : Bool)
    (size : USize) (limit : Nat) (eager micro : Bool) (quota w : Nat) : IO UInt32 := do
  if micro then return ← microPipe std dict ext size limit quota w
  let source ← IO.getStdin
  let sink ← IO.getStdout
  let mut state := Brotli.Rolling.start std.context dict ext
  repeat
    let input ← source.read size
    if input.isEmpty then
      if state.finish then return 0
      return ← failWith 9 "Incomplete or invalid Brotli stream, or output limit exceeded."
    if quota > 0 then
      let some after ← limitedStep limit quota state input.toList
        | return ← failWith 9 "Invalid Brotli block alignment."
      state := after
    else
      let some next := (if eager then state.eager limit input.toList
          else some (state.feed limit input.toList))
        | return ← failWith 9 "Invalid Brotli block alignment."
      unless next.out.isEmpty do
        sink.write ⟨next.out⟩
        sink.flush
      state := next.drain
  return 1

def brotliPipe (size : USize) (ext : Bool) (args : List String) : IO UInt32 := do
  let bad := failWith 1 "Expected OUTPUT_LIMIT [eager|quota BYTES|literal BYTES|staged BYTES FIELD_BITS], optionally raw|serialized PATH for Shared Brotli."
  let value::more := args | return ← bad
  let some limit := value.toNat? | return ← bad
  let (eager,micro,quota,w,more) ← match more with
    | "eager" :: rest => pure (true,false,0,0,rest)
    | "staged" :: n :: bits :: rest => do
      let some q := n.toNat? | return ← bad
      let some w := bits.toNat? | return ← bad
      if q == 0 || w < 24 then return ← bad
      pure (true,true,q,w,rest)
    | mode :: n :: rest => do
      if mode != "quota" && mode != "literal" then pure (false,false,0,0,more) else
        let some q := n.toNat? | return ← bad
        if q == 0 then return ← bad
        pure (true,mode == "literal",q,0,rest)
    | other => pure (false,false,0,0,other)
  let some std := Brotli.standard | return ← failWith 7 "Built-in dictionary validation failed."
  match more with
  | [] => brotli std (Brotli.ordinary std) ext size limit eager micro quota w
  | [kind,path] =>
    unless ext && (kind == "raw" || kind == "serialized") do return ← bad
    let xs := (← IO.FS.readBinFile path).toList
    let file := if kind == "raw" then
        if xs.length ≤ Shared.maxPrefix true then some (Shared.File.mk xs {}) else none
      else Shared.File.read true xs
    let some d := file | return ← failWith 7 "Invalid Shared Brotli dictionary."
    brotli std (d.compile std) ext size limit eager micro quota w
  | _ => bad

def main (args : List String) : IO UInt32 := do
  let usage := failWith 1
    "Usage  Pipe deflate INPUT_BYTES REFILL_BYTES OUTPUT_LIMIT | gzip[-member] INPUT_BYTES OUTPUT_LIMIT | zlib INPUT_BYTES OUTPUT_LIMIT [PRESET_PATH] | zstd[-inclusive] INPUT_BYTES OUTPUT_LIMIT [window MAX_WINDOW] [raw|formatted PATH] | br INPUT_BYTES OUTPUT_LIMIT [eager|quota BYTES|literal BYTES|staged BYTES FIELD_BITS] | br-shared INPUT_BYTES OUTPUT_LIMIT [eager|quota BYTES|literal BYTES|staged BYTES FIELD_BITS] [raw|serialized PATH]"
  let format::bytes::other := args | return ← usage
  let some n := bytes.toNat? | return ← usage
  if n == 0 || n.toUSize.toNat != n then return ← usage
  let size := n.toUSize
  match format,other with
  | "deflate",[cap,k] =>
    let some width := cap.toNat? | return ← usage
    let some budget := k.toNat? | return ← usage
    raw size width budget
  | "br",args => brotliPipe size false args
  | "br-shared",args => brotliPipe size true args
  | "zstd",args => zstdPipe Zstd.http size args
  | "zstd-inclusive",args => zstdPipe {Zstd.http with rule := .inclusive} size args
  | "gzip",[k] =>
    let some budget := k.toNat? | return ← usage
    members size budget
  | "gzip-member",[k] =>
    let some budget := k.toNat? | return ← usage
    let m := Gzip.Incremental.wrapper.machine
    framed m.processor (m.initial budget) size
  | "zlib",[k] =>
    let some budget := k.toNat? | return ← usage
    let m := Zlib.Incremental.bare.machine
    framed m.processor (m.initial budget) size
  | "zlib",[k,file] =>
    let some budget := k.toNat? | return ← usage
    let d := (← IO.FS.readBinFile file).toList
    let m := (Zlib.Incremental.wrapper (some d)).machine
    framed m.processor (m.initial budget) size
  | _,_ => usage
