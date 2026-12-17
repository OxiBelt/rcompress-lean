import RCompress.Formats.Zlib.Preset.DecisionNibbles

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

/-- The first comparison is the least significant digit. -/
def digits : List Code → Nat
  | [] => 0
  | x :: xs => x.val + 11*digits xs

def digit (w : Nat) : Code := ⟨w%11,Nat.mod_lt _ (by decide)⟩
def unpackList : Nat → Nat → List Code
  | 0,_ => []
  | n+1,w => digit w :: unpackList n (w/11)

def readAt (w i : Nat) := digit (w/11^i)

theorem count (n w : Nat) : (unpackList n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [unpackList,List.length_cons,ih]

theorem compact (xs : List Code) : digits xs < 11^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih => rw [digits,List.length_cons,Nat.pow_succ];have := x.isLt;omega

theorem code (xs : List Code) : unpackList xs.length (digits xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : digit (x.val+11*digits xs) = x :=
      Fin.ext (by simp [digit,Nat.mod_eq_of_lt x.isLt])
    rw [List.length_cons,digits,unpackList,h,Nat.add_mul_div_left _ _ (by decide : 0 < 11),
      Nat.div_eq_of_lt x.isLt,Nat.zero_add,ih]

theorem dense {n w : Nat} (ok : w < 11^n) : digits (unpackList n w) = w := by
  induction n generalizing w with
  | zero => rw [Nat.pow_zero] at ok;rw [unpackList,digits];omega
  | succ n ih =>
    rw [Nat.pow_succ] at ok
    have le := (Nat.div_lt_iff_lt_mul (by decide : 0 < 11)).mpr ok
    rw [unpackList,digits,ih le]
    exact Nat.mod_add_div ..

theorem access {i n : Nat} (w : Nat) (ok : i < n) :
    (unpackList n w)[i]? = some (readAt w i) := by
  induction n generalizing i w with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [unpackList,readAt]
    | succ i =>
      rw [unpackList,List.getElem?_cons_succ,ih _ (by omega),readAt,readAt,
        Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 11]

theorem field {xs : List Code} {i : Nat} (h : i < xs.length) :
    xs[i]? = some (readAt (digits xs) i) := by
  have eq := access (digits xs) h
  rwa [code] at eq

end Signature

end RCompress.Zlib.Preset
