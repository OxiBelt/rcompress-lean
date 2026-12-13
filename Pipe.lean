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

def main (args : List String) : IO UInt32 := do
  let usage := failWith 1
    "Usage  Pipe deflate INPUT_BYTES REFILL_BYTES OUTPUT_LIMIT | gzip[-member] INPUT_BYTES OUTPUT_LIMIT | zlib INPUT_BYTES OUTPUT_LIMIT [PRESET_PATH]"
  let format::bytes::other := args | return ← usage
  let some n := bytes.toNat? | return ← usage
  if n == 0 || n.toUSize.toNat != n then return ← usage
  let size := n.toUSize
  match format,other with
  | "deflate",[cap,k] =>
    let some width := cap.toNat? | return ← usage
    let some budget := k.toNat? | return ← usage
    raw size width budget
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
