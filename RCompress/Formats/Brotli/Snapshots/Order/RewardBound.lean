import RCompress.Formats.Brotli.Snapshots.Order.CompactInvariant

namespace RCompress.Brotli.Snapshots.OrderDP

def Bounded (gain : Reward) (n cap : Nat) := ∀ m, m < 2^n → gain m ≤ cap

theorem scoreBound {gain : Reward} {n cap : Nat} (cost : Bounded gain n cap)
    {xs : List Nat} (small : ∀ i ∈ xs, i < n) : score gain xs ≤ xs.length*cap := by
  induction xs with
  | nil => simp [score]
  | cons i xs ih =>
    have h := cost _ (bounded small)
    have lower := ih (fun k hk => small k (List.mem_cons_of_mem i hk))
    rw [score,List.length_cons,Nat.succ_mul]
    omega

theorem limits {gain : Reward} {n m cap : Nat} (cost : Bounded gain n cap)
    (lt : m < 2^n) :
    (link (result n gain m)).total ≤ n*cap ∧
    ((link (result n gain m)).label < n ∨ (link (result n gain m)).label = 0) := by
  have ok : Best gain (members n m) (result n gain m) := solved lt
  have small : ∀ i ∈ (result n gain m).rev, i < n :=
    fun i h => (present.mp (ok.1.mem_iff.mp h)).1
  constructor
  · have len := ok.1.length_eq
    have eq := ok.2.1
    change (result n gain m).total ≤ _
    rw [eq]
    exact Nat.le_trans (scoreBound cost small)
      (Nat.mul_le_mul_right cap (by rw [len];exact lengthBound n m))
  · unfold link
    cases h : (result n gain m).rev with
    | nil => exact .inr rfl
    | cons x xs =>
      rw [h] at small
      exact .inl (small x List.mem_cons_self)

theorem smallLink {gain : Reward} {n m : Nat} (alphabet : n ≤ 16)
    (reward : Bounded gain n (2^24-1)) (lt : m < 2^n) :
    let v := link (result n gain m)
    v.total < 2^28 ∧ v.label < 16 := by
  have h := limits reward lt
  dsimp only
  omega

end RCompress.Brotli.Snapshots.OrderDP
