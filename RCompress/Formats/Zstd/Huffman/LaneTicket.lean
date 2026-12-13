import RCompress.Formats.Zstd.Huffman.Forward

namespace RCompress.Zstd.Huffman.Forward
open Literals

inductive Ticket where
  | one (a : Nat)
  | four (a b c d : Nat)
  deriving Repr, DecidableEq

def Ticket.bytes : Ticket → Nat
  | .one a => a/8+1
  | .four a b c d => 10+a/8+b/8+c/8+d/8

def Ticket.multi : Ticket → Bool
  | .one _ => false
  | .four .. => true

def Ticket.write (t : Array Wire.Reservoir) (xs : Bytes) : Ticket → Bytes
  | .one a => emit t a xs
  | .four a b c d =>
    joinFour (emit t a (lane xs 0)) (emit t b (lane xs 1))
      (emit t c (lane xs 2)) (emit t d (fourth xs))

def exactTicket (b : Book) (xs : Bytes) (four : Bool) :=
  if four then
    Ticket.four (bodyBits b (lane xs 0)) (bodyBits b (lane xs 1))
      (bodyBits b (lane xs 2)) (bodyBits b (fourth xs))
  else Ticket.one (bodyBits b xs)

theorem written (b : Book) (xs : Bytes) (four : Bool) :
    (exactTicket b xs four).write (table b) xs = packStreams b four xs := by
  cases four
  · exact emit_eq rfl
  · simp only [exactTicket,↓reduceIte,Ticket.write]
    rw [emit_eq rfl,emit_eq rfl,emit_eq rfl,emit_eq rfl]
    rfl

theorem predicted (b : Book) (xs : Bytes) (four : Bool) :
    (exactTicket b xs four).bytes = (packStreams b four xs).length := by
  cases four
  · exact (one_size ..).symm
  · rw [four_size]
    simp only [exactTicket,↓reduceIte,Ticket.bytes,streamSize]
    omega

/-- Collect lane offsets at the same time as testing support. -/
def price (b : Book) (xs : Bytes) (four : Bool) : Option Ticket := do
  let a := b.widths.toArray
  if four then
    let u ← scan a 0 (lane xs 0)
    let v ← scan a 0 (lane xs 1)
    let w ← scan a 0 (lane xs 2)
    let z ← scan a 0 (fourth xs)
    some (.four u v w z)
  else
    some (.one (← scan a 0 xs))

variable {b : Book} {xs : Bytes} {p : Ticket} {four : Bool}

theorem price_exact : price b xs four = some p ↔
    Supported b.alphabet xs ∧ p = exactTicket b xs four := by
  cases four with
  | false =>
    simp only [price,exactTicket,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff,scan_exact,Option.some.injEq,Nat.zero_add]
    constructor
    · rintro ⟨_,⟨h,rfl⟩,eq⟩;exact ⟨h,eq.symm⟩
    · rintro ⟨h,rfl⟩;exact ⟨_,⟨h,rfl⟩,rfl⟩
  | true =>
    simp only [price,exactTicket,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,scan_exact,
      Option.some.injEq,Nat.zero_add,parts b xs]
    constructor
    · rintro ⟨_,⟨hx,rfl⟩,_,⟨hy,rfl⟩,_,⟨hz,rfl⟩,_,⟨hw,rfl⟩,eq⟩
      exact ⟨⟨hx,hy,hz,hw⟩,eq.symm⟩
    · rintro ⟨⟨hx,hy,hz,hw⟩,rfl⟩
      exact ⟨_,⟨hx,rfl⟩,_,⟨hy,rfl⟩,_,⟨hz,rfl⟩,_,⟨hw,rfl⟩,rfl⟩

theorem predicts (b : Book) (xs : Bytes) :
    (price b xs (layout xs.length)).map Ticket.bytes = preview b xs := by
  apply Option.ext
  intro n
  rw [Option.map_eq_some_iff,preview_exact]
  simp only [price_exact]
  exact ⟨fun ⟨_,⟨live,eq⟩,same⟩ => ⟨live,by rw [eq,predicted] at same;exact same.symm⟩,
    fun ⟨live,eq⟩ => ⟨_,⟨live,rfl⟩,by rw [predicted,eq]⟩⟩

end RCompress.Zstd.Huffman.Forward
