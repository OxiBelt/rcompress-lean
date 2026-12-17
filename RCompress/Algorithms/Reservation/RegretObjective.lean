import RCompress.Algorithms.Reservation.EarlyRegret
import RCompress.Algorithms.Reservation.OracleMinimum

namespace RCompress.LZ.Reservation

namespace Regret

def baseline (p : Budget) (n : Nat) :=
  ((oracle p n).getD []).sum

def worst (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::is => max (f i) (worst f is)

def loss (p : Budget) (v : Nat) (xs : List Nat) :=
  worst (fun n => (atDemand n xs).writes - baseline p n) (List.range' 1 v)

theorem worstIff (f : Nat → Nat) (points : List Nat) (g : Nat) :
    worst f points ≤ g ↔ ∀ n ∈ points, f n ≤ g := by
  induction points with
  | nil => simp [worst]
  | cons i is ih => rw [worst,Nat.max_le,ih,List.forall_mem_cons]

variable {p : Budget} {v g n : Nat} {xs ys : List Nat}

theorem bestCost (ok : Best p n ys) : baseline p n = ys.sum := by
  rw [baseline,correct.mpr ok]
  rfl

theorem lossIff (ok : Valid p v xs) :
    loss p v xs ≤ g ↔ Within p v xs g := by
  rw [loss,worstIff]
  simp only [List.mem_range'_1]
  constructor
  · intro bound n pos le zs ready
    have cost := bound n ⟨pos,by omega⟩
    obtain ⟨ys,_,best⟩ := attained ⟨zs,ready⟩
    rw [bestCost best] at cost
    have low := best.2 _ ready
    omega
  · intro valid n mem
    obtain ⟨ys,_,best⟩ := attained (monotoneExistence ok (by omega : n ≤ v))
    rw [bestCost best]
    have := valid n mem.1 (by omega) ys best.1
    omega

def Winner (p : Budget) (v : Nat) (xs : List Nat) :=
  Valid p v xs ∧ ∀ ys, Valid p v ys →
    loss p v xs ≤ loss p v ys ∧ (loss p v ys ≤ loss p v xs → xs.sum ≤ ys.sum)

end Regret

end RCompress.LZ.Reservation
