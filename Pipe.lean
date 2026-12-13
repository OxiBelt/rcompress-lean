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

def main (args : List String) : IO UInt32 := do
  let usage := failWith 1 "Usage  Pipe deflate INPUT_BYTES REFILL_BYTES OUTPUT_LIMIT"
  let ["deflate",bytes,cap,k] := args | return ← usage
  let some n := bytes.toNat? | return ← usage
  let some width := cap.toNat? | return ← usage
  let some budget := k.toNat? | return ← usage
  if n == 0 || n.toUSize.toNat != n then return ← usage
  raw n.toUSize width budget
