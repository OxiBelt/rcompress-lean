import RCompress.Prefix.ThresholdQuotient
import RCompress.Formats.Zstd.Huffman.Streams

namespace RCompress.Zstd.Huffman.Validation
open Wire PrefixCode

abbrev Engine := Bits → Option Bits

def reference (a : Alphabet) (bs : Bits) : Option Bits := do
  let (x,r) ← a.parse bs
  if x < 256 then some r else none

/-- All books parsed from the wire use the first case. Preserve the
    general evaluator even for synthetic caller-supplied alphabets. -/
def compile (b : Book) : Engine :=
  if Threshold.Full b.widths then Threshold.next (Threshold.row b.widths)
  else reference b.alphabet

theorem parsed {b : Book} {data : Bytes} (ok : BookSpec b data) :
    compile b = Threshold.next (Threshold.row b.widths) := by
  rw [compile,ite_eq_left (Threshold.from_book ok)]

theorem compile_eq (b : Book) : compile b = reference b.alphabet := by
  rw [compile]
  split
  next full =>
    funext bs
    rw [Threshold.book_eq full,reference]
    cases e : b.alphabet.parse bs with
    | none => rfl
    | some pair =>
      obtain ⟨x,r⟩ := pair
      have pos : 0 < width b.widths x := (b.alphabet.parse_iff.mp e).1
      have bound := Nat.lt_of_lt_of_le (width_pos pos) full.2.2
      simp [bound]
  next => rfl

def symbols (f : Engine) : Nat → Bits → Option Bits
  | 0,bs => some bs
  | n+1,bs =>
    match f bs with
    | none => none
    | some r => symbols f n r

theorem symbols_eq (b : Book) (n : Nat) (bs : Bits) :
    symbols (compile b) n bs = (readSymbols b.alphabet n bs).map Prod.snd := by
  rw [compile_eq]
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [symbols,reference,readSymbols]
    cases b.alphabet.parse bs with
    | none => rfl
    | some pair =>
      obtain ⟨x,r⟩ := pair
      simp only [Option.bind_eq_bind,Option.bind_some]
      by_cases lt : x < 256
      · simp only [lt,↓reduceIte,ih]
        cases readSymbols b.alphabet n r <;> rfl
      · simp [lt]

def stream (f : Engine) (n : Nat) (raw : Bytes) : Option Unit := do
  let bs ← Reverse.read raw
  let r ← symbols f n bs
  if r = [] then some () else none

theorem stream_eq (b : Book) (n : Nat) (raw : Bytes) :
    stream (compile b) n raw = (readStream b.alphabet n raw).map (fun _ => ()) := by
  rw [stream,readStream]
  cases Reverse.read raw with
  | none => rfl
  | some bs =>
    simp only [Option.bind_eq_bind,Option.bind_some,symbols_eq]
    cases readSymbols b.alphabet n bs with
    | none => rfl
    | some pair =>
      obtain ⟨_,r⟩ := pair
      simp only [Option.map_some,Option.bind_some]
      split <;> rfl

end RCompress.Zstd.Huffman.Validation
