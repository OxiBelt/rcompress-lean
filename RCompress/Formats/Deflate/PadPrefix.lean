import RCompress.Cost.FillerOptimal
import RCompress.Formats.Deflate.AlignJoin

namespace RCompress.Deflate.Splice.Pad
open Wire Align

def tag (a b : Bool) : Bits := [false,a,b]
def matchesTag (h : Bits) (a b : Bool) := h.take 3 = (tag a b).take h.length

def matchBits (h data : Bits) := data.take h.length = h

theorem needs {data h : Bits} {a b : Bool} (prefix3 : data.take 3 = tag a b)
    (ok : matchBits h data) : matchesTag h a b := by
  rw [matchesTag,← prefix3,List.take_take,Nat.min_comm,← List.take_take,ok]

theorem enough {data h : Bits} {a b : Bool}
    (given : data.take h.length = (tag a b).take h.length ++ h.drop 3)
    (first : matchesTag h a b) : matchBits h data := by
  rw [matchBits,given,← first,List.take_append_drop]

def stored (h : Bits) : Piece := .stored (h.drop 3) []

def hint (h : Bits) : Filler.Hint := ⟨value (h.drop 3)%16,Nat.mod_lt _ (by decide)⟩

def generated (p : Nat) (h : Bits) := Filler.block (hint h) (Filler.choose p)

theorem givenRaw {h : Bits} {p : Nat} (ok : h.length = padding p) :
    (before p [stored h]).take h.length = (tag false false).take h.length ++ h.drop 3 := by
  have fits : (h.drop 3).length ≤ padding (p+3) := by
    rw [List.length_drop,ok];unfold padding;omega
  have initial : ∃ xs, before p [stored h] = tag false false ++ (h.drop 3 ++ xs) := by
    simp only [stored,before,Piece.bits,List.append_nil,adjust,
      List.take_of_length_le fits,List.append_assoc,tag,List.cons_append,List.nil_append]
    exact ⟨_,rfl⟩
  obtain ⟨xs,eq⟩ := initial
  rw [eq,List.take_append,List.take_append_of_le_length
    (by simp [tag]),show (tag false false).length = 3 from rfl]
  rw [List.take_of_length_le (l := h.drop 3) (by simp)]

theorem hint_eq {h : Bits} (le : h.length < 8) :
    (low 4 (hint h).val).take (h.length-3) = h.drop 3 := by
  have right : (h.drop 3).length ≤ 4 := by rw [List.length_drop];omega
  have fits : value (h.drop 3) < 16 := Nat.lt_of_lt_of_le (value_bound _)
    (Nat.pow_le_pow_right (by decide : 0 < 2) right)
  have trunc (n : Nat) (k : Nat) (lt : k ≤ 4) : (low 4 n).take k = low k n := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [show (hint h).val = value (h.drop 3) from Nat.mod_eq_of_lt fits,trunc _ _ (by omega),← List.length_drop (l := h),low_value]

theorem givenDynamic {h : Bits} (p : Nat) (le : h.length < 8) :
    (before p [generated p h]).take h.length = (tag false true).take h.length ++ h.drop 3 := by
  rw [before,before,List.append_nil,generated,← Nat.min_eq_left (by omega : h.length ≤ 7),
    ← List.take_take,Filler.prefixOf,List.take_append]
  rw [Nat.min_eq_left (by omega : h.length ≤ 7),show [false,false,true].length = 3 from rfl,hint_eq le]
  rfl

end RCompress.Deflate.Splice.Pad
