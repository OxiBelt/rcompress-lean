import RCompress.Formats.Deflate.Coupled.NibbleBooks

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def offset (a : Window) (x : UInt8) := x.toNat-a.val

theorem relative {a : Window} {x : UInt8} (ok : contains a x) :
    offset a x < 15 ∧ a.val+offset a x = x.toNat := by
  unfold contains at ok
  unfold offset
  omega

theorem emptyBase (a : Window) : base .shorterFirst (widths a) 4 = 0 := by
  simp [base,used,widths,List.count_replicate]

theorem preceding (a : Window) {i : Nat} (hi : i ≤ 256) :
    ((widths a).take i).count 4 = min (i-a.val) 15 := by
  rw [widths,List.take_append_of_le_length (by simp;omega)]
  simp only [List.take_append,List.take_replicate,List.count_append,List.count_replicate,
    List.length_replicate]
  simp

theorem literal {a : Window} {x : UInt8} (ok : contains a x) :
    (books a).ll.word x.toNat = high 4 (offset a x) := by
  have hi : x.toNat ≤ 256 := Nat.le_of_lt x.toNat_lt
  change word .shorterFirst (widths a) x.toNat = _
  simp only [word,atIndex a hi,ite_eq_left (show a.val ≤ x.toNat ∧
    x.toNat < a.val+15 ∨ x.toNat = 256 from .inl ok)]
  rw [numeral,emptyBase,preceding _ hi,Nat.zero_add]
  exact congrArg (high 4) (Nat.min_eq_left (Nat.le_of_lt (relative ok).1))

theorem ending (a : Window) : (books a).ll.word 256 = high 4 15 := by
  change word .shorterFirst (widths a) 256 = _
  simp only [word,atIndex a (Nat.le_refl 256),or_true,↓reduceIte]
  rw [numeral,emptyBase,preceding _ (Nat.le_refl _),Nat.zero_add,
    Nat.min_eq_right (by omega)]

def canonical (a : Window) (xs : Bytes) : Bits :=
  xs.flatMap (fun x => high 4 (offset a x)) ++ high 4 15

theorem payload {a : Window} {xs : Bytes} (ok : Within a xs) :
    (model a).payload (xs.map Token.lit) = canonical a xs := by
  induction xs with
  | nil => exact ending a
  | cons x xs ih =>
    obtain ⟨on,tail⟩ := List.forall_mem_cons.mp ok
    change (books a).ll.word x.toNat ++ (model a).payload (xs.map Token.lit) = _
    rw [literal on,ih tail]
    simp [canonical]

theorem payloadSize (a : Window) (xs : Bytes) :
    (canonical a xs).length = 4*xs.length+4 := by
  induction xs with
  | nil => simp [canonical]
  | cons x xs ih =>
    rw [show canonical a (x::xs) = high 4 (offset a x) ++ canonical a xs by simp [canonical],
      List.length_append,high_length,ih,List.length_cons]
    omega

end RCompress.Deflate.Coupled.Nibble
