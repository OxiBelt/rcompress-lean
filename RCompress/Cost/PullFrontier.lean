import Std

namespace RCompress.Pull

/-- q units of capacity over b issued pulls. -/
def Fits (n q b : Nat) := n ≤ q*b

def Pareto (n q b : Nat) :=
  Fits n q b ∧ ∀ x y, Fits n x y → x ≤ q → y ≤ b → x = q ∧ y = b

def calls (n q : Nat) := (n-1)/q+1

variable {n q b : Nat}

theorem uniform (b q : Nat) : (List.replicate b q).sum = q*b := by
  induction b with
  | zero => simp
  | succ b ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.mul_succ,Nat.add_comm]

theorem realizable : Fits n q b ↔
    ∃ schedule : List Nat, schedule.length = b ∧ n ≤ schedule.sum ∧ ∀ z ∈ schedule, z ≤ q := by
  constructor
  · intro enough
    refine ⟨List.replicate b q,List.length_replicate,?_,by simp⟩
    rw [uniform];exact enough
  · rintro ⟨z,rfl,enough,cap⟩
    apply Nat.le_trans enough
    clear enough
    induction z with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨top,rest⟩ := List.forall_mem_cons.mp cap
      rw [List.sum_cons,List.length_cons,Nat.mul_succ]
      have := ih rest;omega

theorem calls_iff (pos : 0 < n) (yes : 0 < q) : calls n q ≤ b ↔ Fits n q b := by
  rw [calls,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul yes,Nat.mul_comm b,Fits];omega

theorem lower (ok : Pareto n q b) (left : 0 < q) (right : 0 < b) :
    q * (b-1) < n ∧ (q-1)*b < n := by
  constructor
  · apply Nat.lt_of_not_ge;intro h
    have := ok.2 q (b-1) h (Nat.le_refl _) (by omega)
    omega
  · apply Nat.lt_of_not_ge;intro h
    have := ok.2 (q-1) b h (by omega) (Nat.le_refl _)
    omega

theorem exact (enough : Fits n q b) (top : q*(b-1) < n) (side : (q-1)*b < n) : Pareto n q b := by
  refine ⟨enough,?_⟩
  intro x y reach a bnd
  unfold Fits at reach
  constructor
  · by_cases eq : x = q
    · assumption
    · have := Nat.mul_le_mul (by omega : x ≤ q-1) bnd;omega
  · by_cases eq : y = b
    · assumption
    · have := Nat.mul_le_mul a (by omega : y ≤ b-1);omega

theorem symmetry : Pareto n q b ↔ Pareto n b q := by
  have swap : ∀ x y, Fits n x y → Fits n y x := by simp [Fits,Nat.mul_comm]
  constructor <;> intro h <;> exact
    ⟨swap _ _ h.1,fun x y reach a b => (h.2 y x (swap _ _ reach) b a).symm⟩

def side (n : Nat) := (n-1).sqrt

theorem region (pos : 0 < n) :
    side n * side n < n ∧ n ≤ (side n+1)*(side n+1) := by
  have := Nat.sqrt_le (n-1)
  have big := Nat.lt_succ_sqrt (n-1)
  simp only [Nat.succ_eq_add_one] at big
  unfold side;omega

theorem upper (pos : 0 < n) (small : q ≤ side n) (fit : Fits n q b) : side n < b := by
  unfold Fits at fit
  apply Nat.lt_of_not_ge;intro bad
  have := Nat.mul_le_mul small bad
  have := (region pos).1;omega

theorem corner (pos : 0 < n) (yes : 0 < q) (small : q ≤ side n) :
    Pareto n q (calls n q) := by
  have fit := (calls_iff pos yes).mp (Nat.le_refl _)
  have tall := upper pos small fit
  have top : q*(calls n q-1) < n := Nat.lt_of_not_ge fun bad => by
    have := (calls_iff pos yes).mpr bad
    have : 0 < calls n q := Nat.zero_lt_succ _
    omega
  apply exact fit top
  rw [Nat.sub_mul,Nat.one_mul]
  rw [Nat.mul_sub,Nat.mul_one] at top
  omega

end RCompress.Pull
