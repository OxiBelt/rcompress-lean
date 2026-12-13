import RCompress.Formats.Deflate.WindowChoice
import RCompress.Formats.Deflate.InspectZlib

namespace RCompress.Deflate.Repack
open LZ Context Inspect

def tokens (refill : Nat) (body : Bytes) : Option (List Token) :=
  match (Live.tokens .complete refill body).1 with
  | .done ts [] => some ts
  | _ => none

variable {refill k level : Nat} {body bs out target : Bytes} {ts : List Token}
    {supplied : Option Bytes} {part : Part Gzip.Header}

theorem tokens_iff : tokens refill body = some ts ↔ Spells .complete body ts := by
  rw [tokens,← Context.parse refill]
  cases (Live.tokens .complete refill body).1 with
  | done items tail => cases tail <;> simp
  | more | bad => simp

def zFrame (level : Nat) (v : Data) (body : Bytes) (ts : List Token) :=
  bodyFor (tune (Credit.bill ts).reach level false) none v body

def withZlib (refill k level : Nat) (bs : Bytes) := do
  let (part,rest) ← member refill k bs
  if rest ≠ [] then none else
    let ts ← tokens refill part.payload
    return zFrame level part.info part.payload ts

def gFrame (info : Data) (body : Bytes) :=
  ({} : Gzip.Header).bytes ++ body ++ trailer info

def withGzip (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) := do
  let (part,rest) ← zlib supplied refill k bs
  if rest ≠ [] then none else
    let ts ← tokens refill part.payload
    if (Credit.bill ts).seed = 0 then some (gFrame part.info part.payload)
    else none

theorem zValid (shape : Spells .complete body ts) (raw : Stream .complete 32768 [] out body)
    (level : Nat) : Zlib.Stream none out (zFrame level (data out) body ts) := by
  have ok := tuned (flag := false) (level := level) shape raw (shape.output.mp raw)
  exact emitZlib ok.1 (by simp [tune]) ok.2.1

theorem gValid (raw : Stream .complete 32768 [] out body) :
    Gzip.Member out (gFrame (data out) body) := Inspect.emit Gzip.default_valid raw

theorem zCost (level : Nat) (v : Data) (body : Bytes) (ts : List Token) :
    (zFrame level v body ts).length = body.length+6 := by
  simp [zFrame,bodyFor,tune,preset,Zlib.dictID,Zlib.Header.bytes]

theorem gCost (v : Data) (body : Bytes) : (gFrame v body).length = body.length+18 := by
  simp only [gFrame,trailer,List.length_append,Wire.little_length,
    show ({} : Gzip.Header).bytes.length = 10 by decide +kernel]
  omega

end RCompress.Deflate.Repack
