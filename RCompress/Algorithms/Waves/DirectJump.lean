import RCompress.Algorithms.Waves.DirectWitness
import RCompress.Algorithms.Waves.RunGeneration

namespace RCompress.LZ.Wave.Direct

/-- First consume the free incoming lanes. Charge the remainder
    via the quotient and remainder of its last zero-based index. -/
def charge (a : Carry) (k j : Nat) : Carry :=
  ⟨a.issued+j/k+1,j%k+1⟩

def jump (a : Carry) (k n : Nat) :=
  let free := k-a.used
  if n ≤ free then ⟨a.issued,a.used+n⟩
  else charge a k (n-free-1)

variable {w k : Nat} {x : Op}

theorem successor (a : Carry) (pos : 0 < k) (j : Nat) :
    charge a k (j+1) = offer (charge a k j) k := by
  by_cases single : k = 1
  · simp [charge,offer,single,Nat.add_assoc,Nat.mod_one]
  have wide : 1 < k := by omega
  have rem := Nat.mod_lt j pos
  rw [charge,offer,charge,Nat.add_div pos,Nat.add_mod,
    Nat.div_eq_of_lt wide,Nat.mod_eq_of_lt wide,Nat.add_zero]
  by_cases fit : j%k+1 < k
  · rw [ite_eq_right (Nat.not_le_of_gt fit),ite_eq_left fit,Nat.mod_eq_of_lt fit]
    rfl
  · have eq : j%k+1 = k := by omega
    rw [ite_eq_left (Nat.le_of_not_gt fit),ite_eq_right fit,eq,Nat.mod_self]
    rfl

theorem step (a : Carry) (pos : 0 < k) (n : Nat) :
    jump a k (n+1) = offer (jump a k n) k := by
  by_cases earlier : n < k-a.used
  · rw [jump,ite_eq_left (show n+1 ≤ k-a.used from earlier),jump,ite_eq_left (Nat.le_of_lt earlier),offer]
    dsimp only
    rw [ite_eq_left (by omega)]
    simp [Nat.add_assoc]
  by_cases filled : n = k-a.used
  · have l : ¬n+1 ≤ k-a.used := by omega
    rw [jump,ite_eq_right l,jump,ite_eq_left (Nat.le_of_eq filled),offer]
    simp only [charge,show n+1-(k-a.used)-1 = 0 by omega,Nat.zero_div,Nat.zero_mod,Nat.add_zero]
    rw [ite_eq_right (by omega)]
  · have more : k-a.used < n := by omega
    simp only [jump,ite_eq_right (by omega : ¬n+1 ≤ k-a.used),ite_eq_right (Nat.not_le_of_gt more)]
    rw [show n+1-(k-a.used)-1 = (n-(k-a.used)-1)+1 by omega,successor a pos]

theorem constant (a : Carry) (pos : 0 < capacity w x) (n : Nat) :
    scan w a (List.replicate n x) = jump a (capacity w x) n := by
  induction n with
  | zero => simp [scan,jump]
  | succ n ih =>
    rw [List.replicate_succ',append,ih,step a pos]
    rfl

end RCompress.LZ.Wave.Direct

namespace RCompress.LZ.Wave.Direct

variable {w k : Nat} {x : Op}

theorem zero (a : Carry) (k : Nat) : jump a k 0 = a := by simp [jump]

theorem front (a : Carry) (pos : 0 < k) (n : Nat) :
    jump a k (n+1) = jump (offer a k) k n := by
  induction n with
  | zero => rw [step a pos,zero,zero]
  | succ n ih => rw [step a pos,ih,step _ pos]

theorem concat (a : Carry) (pos : 0 < k) (m n : Nat) :
    jump a k (m+n) = jump (jump a k m) k n := by
  induction n with
  | zero => rw [zero];rfl
  | succ n ih => rw [← Nat.add_assoc,step a pos,ih,step _ pos]

theorem price (a : Carry) (k n : Nat) :
    (jump a k n).issued = a.issued + rounds k (n-(k-a.used)) := by
  rw [jump,rounds]
  split
  next small => rw [ite_eq_left (by omega)];rfl
  next large => rw [ite_eq_right (by omega)];simp [charge,Nat.add_assoc]

theorem last (a : Carry) (positive : 0 < k) (n : Nat) :
    0 < (jump a k (n+1)).used ∧ (jump a k (n+1)).used ≤ k := by
  rw [step a positive]
  exact next_used positive

open Shortcut.Bands

def stride (w : Nat) (a : Carry) (r : Run) :=
  jump a (min w r.distance) r.count

theorem runs (a : Carry) (rs : List Run) (wide : 0 < w)
    (ok : ∀ r ∈ rs, 0 < r.distance) :
    rs.foldl (stride w) a = scan w a (expand rs) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    have ⟨pos,more⟩ := List.forall_mem_cons.mp ok
    have eq : expand (r::rs) = List.replicate r.count (Op.back r.distance) ++ expand rs := rfl
    rw [List.foldl_cons,ih _ more,eq,append,constant a (show 0 < capacity w (.back r.distance)
      from Nat.lt_min.mpr ⟨wide,pos⟩)]
    rfl

theorem grouped {d : Nat} (a : Carry) (wide : 0 < w) (pos : 0 < d) (cap n : Nat) :
    generate (stride w) cap d n a = scan w a (Shortcut.copy cap d n) := by
  rw [fold _ pos,runs _ _ wide,Shortcut.Bands.exact pos]
  exact fun r h => Nat.lt_of_lt_of_le pos (Shortcut.Bands.valid pos h).2.1

end RCompress.LZ.Wave.Direct
