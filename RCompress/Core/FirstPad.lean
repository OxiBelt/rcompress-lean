import RCompress.Core.Packing

namespace RCompress.Wire.FirstPad

def zeros (pos : Nat) : Bits := List.replicate (padding pos) false

def adjust (old fresh : Nat) (cut : Option Nat) (bs : Bits) :=
  match cut with
  | none => bs
  | some n => bs.take n ++ zeros (fresh+n) ++ bs.drop (n+padding (old+n))

def shift (n : Nat) (cut : Option Nat) := cut.map (n+·)

def Fits (old : Nat) (bs : Bits) (cut : Option Nat) :=
  match cut with
  | none => True
  | some n => ∃ pre tail : Bits, pre.length = n ∧ bs = pre ++ zeros (old+n) ++ tail

theorem mod (a b : Nat) (same : a%8 = b%8) : padding a = padding b := by
  simp [padding,same]

theorem earlier (old fresh : Nat) (pre tail : Bits) :
    adjust old fresh (some pre.length) (pre ++ zeros (old+pre.length) ++ tail) =
      pre ++ zeros (fresh+pre.length) ++ tail := by
  rw [List.append_assoc pre (zeros (old+pre.length)) tail,adjust,List.take_left,← List.drop_drop,List.drop_left,
    ← show (zeros (old+pre.length)).length = padding (old+pre.length) by simp [zeros],
    List.drop_left]

theorem behind (old fresh : Nat) (pre tail : Bits) (cut : Option Nat) :
    adjust old fresh (shift pre.length cut) (pre++tail) =
      pre ++ adjust (old+pre.length) (fresh+pre.length) cut tail := by
  cases cut with
  | none => rfl
  | some k =>
    simp only [shift,Option.map_some,adjust,List.take_append,
      List.take_of_length_le (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    rw [Nat.add_assoc pre.length k,← List.drop_drop,List.drop_left]
    simp only [Nat.add_assoc,List.append_assoc]

theorem same {old fresh : Nat} {bs : Bits} {c : Option Nat}
    (ok : Fits old bs c) (eq : old%8 = fresh%8) : adjust old fresh c bs = bs := by
  cases c with
  | none => rfl
  | some n =>
    obtain ⟨pre,tail,rfl,rfl⟩ := ok
    rw [earlier]
    have pad := mod (fresh+pre.length) (old+pre.length) (by omega)
    simp [zeros,pad]

end RCompress.Wire.FirstPad
