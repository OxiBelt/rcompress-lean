import RCompress.Formats.Deflate.PadPrefix

namespace RCompress.Deflate.Splice.Pad
open Wire LZ Align

inductive Method where
  | plain
  | raw
  | fixed (next : Action)
  | tree
  deriving DecidableEq, Repr, Inhabited

def code (p : Nat) (h : Bits) : Method → List Piece
  | .plain => []
  | .raw => [stored h]
  | .fixed a => ten :: pieces (p+10) a
  | .tree => [generated p h]

def charge (p : Nat) : Method → Nat
  | .plain => 0
  | .raw => 35+padding (p+3)
  | .fixed a => endAt (p+10) (pieces (p+10) a) - p
  | .tree => 90 + padding (p+90)

def allows (h : Bits) : Method → Bool
  | .plain => h.isEmpty
  | .raw => h.take 3 == (tag false false).take h.length
  | .fixed _ => h == (ten.bits 0 false).take h.length
  | .tree => h.take 3 == (tag false true).take h.length

def options (p cap : Nat) : List Method :=
  if p%8 = 0 then [.plain] else
  if cap = 0 then [] else
  [.raw,.tree] ++ ((Align.select (p+10) (cap-1)).toList.map Method.fixed)

def candidates (p cap : Nat) (h : Bits) := (options p cap).filter (allows h)

def pick (p cap : Nat) (h : Bits) := (candidates p cap h).minOn? (charge p)

structure Fits (p cap : Nat) (h : Bits) (ps : List Piece) : Prop where
  valid : Parts .complete ps []
  count : ps.length ≤ cap
  aligned : (endAt p ps)%8 = 0
  agrees : matchBits h (before p ps)

variable {p cap : Nat} {h : Bits} {m : Method} {ps : List Piece}

theorem ceiling (p cap : Nat) : (options p cap).length ≤ 3 := by
  unfold options;split
  next => simp
  next =>
    split
    next => simp
    next => cases Align.select (p+10) (cap-1) <;> simp

theorem size (p : Nat) (h : Bits) (m : Method) :
    (encode p (code p h m)).length = charge p m := by
  cases m with
  | plain => rfl
  | raw =>
    simp only [code,stored,charge,encode,List.length_append,List.length_nil,
      Piece.bits,List.length_cons,adjusted,low_length,unpack_length]
    omega
  | fixed a =>
    rw [charge,code,encode,List.length_append,Piece.size,
      show ten.span p = 10 from rfl]
    unfold endAt;omega
  | tree =>
    rw [charge,code,generated,encode,List.length_append,Filler.price,encode,List.length_nil]
    rfl

theorem text (p : Nat) (h : Bits) (m : Method) :
    Parts .complete (code p h m) [] := by
  cases m with
  | plain => exact .nil
  | raw => exact .cons (.stored _ [] (by simp)) .nil
  | fixed a => exact .cons (.fixed (body_encoding.mpr ⟨fixed_ready (.nil []),rfl⟩)) (legitimate ..)
  | tree => exact .cons (Filler.silent ..) .nil

end RCompress.Deflate.Splice.Pad
