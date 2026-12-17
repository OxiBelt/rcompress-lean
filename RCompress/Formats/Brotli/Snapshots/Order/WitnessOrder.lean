import RCompress.Formats.Brotli.Snapshots.Order.SubsetOrders

namespace RCompress.Brotli.Snapshots.OrderDP

def result (n : Nat) (gain : Reward) (m : Nat) :=
  compute n gain (fill n gain m) m

def backtrack (parent : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, m => if m = 0 then [] else
    let i := parent m
    i :: backtrack parent k (drop m i)

variable {n m : Nat} {gain : Reward}

theorem base (n : Nat) (gain : Reward) : result n gain 0 = ⟨0,[]⟩ := by
  have e := (empty (Nat.two_pow_pos n)).mpr rfl
  simp [result,compute,extend,e]

theorem parent {m : Nat} (gain : Reward) (small : m < 2^n) (pos : m ≠ 0) :
    let i := (result n gain m).rev.headD 0
    i ∈ members n m ∧ (result n gain m).rev = i :: (result n gain (drop m i)).rev := by
  have active : members n m ≠ [] := mt (empty small).mp pos
  let p := fun i => read (fill n gain m) (drop m i)
  let i := prior (members n m) active p
  have mem : i ∈ members n m := List.maxOn_mem
  have row : p i = result n gain (drop m i) := entry (earlier mem).1
  have apply : (result n gain m).rev = i :: (p i).rev := by
    rw [result,compute,extend,dite_eq_right active]
  simp only [apply,List.headD_cons,row,mem,and_self]

theorem trace {parent : Nat → Nat}
    (valid : ∀ j, j < 2^n → parent j = (result n gain j).rev.headD 0)
    {k : Nat} (small : m < 2^n) (enough : (members n m).length ≤ k) :
    backtrack parent k m = (result n gain m).rev := by
  induction k generalizing m with
  | zero =>
    have z := (empty small).mp (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough))
    subst m;rw [base];rfl
  | succ k ih =>
    by_cases z : m = 0
    · subst m;simp [base,backtrack]
    have h := OrderDP.parent gain small z
    obtain ⟨mem,eq⟩ := h
    have less := earlier mem
    have len := List.length_erase_of_mem mem
    have sub := ih (Nat.lt_trans less.1 small) (by rw [less.2,len];omega)
    simp only [backtrack,ite_eq_right z,valid m small,sub]
    exact eq.symm

end RCompress.Brotli.Snapshots.OrderDP
