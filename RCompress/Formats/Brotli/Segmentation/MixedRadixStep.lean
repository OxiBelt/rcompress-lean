import RCompress.Formats.Brotli.Segmentation.OneDigitTransfer

namespace RCompress.Brotli.Segment

namespace Joint

theorem carry {s d low a : Nat} (lo : low < s) (hi : a < d) (b x : Nat) :
    update s d x (low+s*(a+d*b)) = low+s*(Segment.step a x)+(s*d)*b := by
  have pos : 0 < s := by omega
  unfold update
  rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lo,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  cases a with
  | zero => simp only [Segment.step,↓reduceIte,Nat.zero_add,Nat.mul_assoc];omega
  | succ a =>
    rw [ite_eq_right (by omega),Segment.step,ite_eq_right (by omega),Nat.succ_sub_one,
      Nat.mul_add,Nat.mul_succ,Nat.mul_assoc]
    omega

def embed (s d low high : Nat) (f : Nat → Nat) (k : Nat) :=
  low+s*(encode d f k+d^k*high)

theorem peel (s d low high : Nat) (f : Nat → Nat) (k : Nat) :
    embed s d low high f (k+1) =
      low+s*(f 0+d*(encode d (fun i => f (i+1)) k+d^k*high)) := by
  rw [embed,encode,Nat.pow_succ',Nat.mul_assoc d,Nat.add_assoc,Nat.mul_add d]

theorem nest (s d low high : Nat) (f : Nat → Nat) (k : Nat) :
    embed s d low high f (k+1) =
      embed (s*d) d (low+s*f 0) high (fun i => f (i+1)) k := by
  rw [peel,embed,Nat.mul_add s,Nat.mul_assoc s,Nat.add_assoc]

theorem carryBound {s d low a : Nat} (lo : low < s) (hi : a < d) : low+s*a < s*d := by
  have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this;omega

def block (s d x c : Nat) : Nat → Nat
  | 0 => c
  | k+1 => block (s*d) d x (update s d x c) k

theorem blockExact {s d x low k : Nat} {f : Nat → Nat}
    (lo : low < s) (hi : x < d) (ok : Bounded d f k) (high : Nat) :
    block s d x (embed s d low high f k) k =
      embed s d low high (fun i => Segment.step (f i) x) k := by
  induction k generalizing s low f with
  | zero => rfl
  | succ k ih =>
    have bound : Segment.step (f 0) x < d := by have := ok 0 (by omega);unfold Segment.step;split <;> omega
    rw [block,peel,carry lo (ok 0 (by omega)),nest s d low high]
    have dyn := ih (carryBound lo bound) (Segment.tail ok)
    exact dyn

end Joint

end RCompress.Brotli.Segment
