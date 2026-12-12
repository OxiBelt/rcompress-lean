import RCompress.Pipeline.Mixed

/-!
A sensitivity analysis. Charge a fixed setup cost once for using both
modes. The grouped realization implements this with at most one switch.
-/
namespace RCompress.LZ.Exchange

variable {a b n u v : Nat} {c : Counts}

def penalty (u v setup : Nat) (c : Counts) :=
  work u v c + if 0 < c.1 ∧ 0 < c.2 then setup else 0

def alternatives (a b n u v : Nat) : List Counts :=
  [(rounds a n, 0), (0, rounds b n), optimize a b n u v]

def tune (a b n u v setup : Nat) :=
  (alternatives a b n u v).minOn (penalty u v setup) (by simp [alternatives])

theorem tune_covers (ha : 0 < a) (hb : 0 < b) (n u v setup : Nat) :
    cover a b n (tune a b n u v setup) := by
  have mem : tune a b n u v setup ∈ alternatives a b n u v := List.minOn_mem
  simp only [alternatives, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with e | e | e <;> rw [e]
  · simpa [cover] using capacity ha n
  · simpa [cover] using capacity hb n
  · exact optimize_covers ha hb n u v

theorem tune_optimal (ha : 0 < a) (hb : 0 < b) (ok : cover a b n c) (u v setup : Nat) :
    penalty u v setup (tune a b n u v setup) ≤ penalty u v setup c := by
  have choose : ∀ x ∈ alternatives a b n u v,
      penalty u v setup (tune a b n u v setup) ≤ penalty u v setup x :=
    fun _ hx => List.apply_minOn_le_of_mem hx
  by_cases x : c.1 = 0
  · apply Nat.le_trans (choose (0, rounds b n) (by simp [alternatives]))
    have le : rounds b n ≤ c.2 := (rounds_le hb).mpr (by simpa [cover, x] using ok)
    simpa [penalty, work, x] using Nat.mul_le_mul_right v le
  by_cases y : c.2 = 0
  · apply Nat.le_trans (choose (rounds a n, 0) (by simp [alternatives]))
    have le : rounds a n ≤ c.1 := (rounds_le ha).mpr (by simpa [cover, y] using ok)
    simpa [penalty, work, y] using Nat.mul_le_mul_right u le
  apply Nat.le_trans (choose (optimize a b n u v) (by simp [alternatives]))
  have base := optimal ha hb ok u v
  unfold penalty
  rw [ite_eq_left (show 0 < c.1 ∧ 0 < c.2 by omega)]
  split <;> omega

theorem tuned_optimal (ha : 0 < a) (hb : 0 < b) {ops : List Op} (ok : Tiling a b n ops)
    (u v setup : Nat) :
    penalty u v setup (count (render a b n (tune a b n u v setup))) ≤
      penalty u v setup (count ops) := by
  apply Nat.le_trans _ (tune_optimal ha hb ok.covers u v setup)
  obtain ⟨x, y⟩ := render_counts ha hb (tune_covers ha hb n u v setup)
  unfold penalty
  apply Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right u x) (Nat.mul_le_mul_right v y))
  split <;> split <;> omega

theorem density_bound (ha : 0 < a) (cheap : b*u ≤ a*v) (ok : cover a b n c) :
    rounds a n * u ≤ work u v c + u := by
  have k := Nat.mul_le_mul_right u (show n ≤ c.1*a + c.2*b from ok)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at k
  have scale := Nat.mul_le_mul_left c.2 cheap
  have lower : n*u ≤ work u v c * a := by
    unfold work
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm u a, Nat.mul_comm v a]
    exact Nat.le_trans k (Nat.add_le_add_left scale _)
  have len : rounds a n * a ≤ n + a := by
    by_cases e : n = 0
    · simp [e, rounds]
    · rw [rounds, ite_eq_right e, Nat.succ_mul, Nat.mul_comm _ a]
      have := Nat.mul_div_le (n-1) a
      omega
  apply Nat.le_of_mul_le_mul_right _ ha
  have ceil := Nat.mul_le_mul_right u len
  rw [Nat.mul_right_comm, Nat.add_mul, Nat.mul_comm a u] at ceil
  rw [Nat.add_mul]
  omega

/-- A coarse but universal break-even threshold. A setup as expensive as
    the dearer wave makes some pure schedule at least as good as any mix. -/
theorem setup_threshold (ha : 0 < a) (hb : 0 < b) (ok : cover a b n c)
    {setup : Nat} (hs : max u v ≤ setup) :
    min (rounds a n * u) (rounds b n * v) ≤ penalty u v setup c := by
  by_cases x : c.1 = 0
  · have le : rounds b n ≤ c.2 := (rounds_le hb).mpr (by simpa [cover, x] using ok)
    exact Nat.le_trans (Nat.min_le_right ..)
      (by simpa [penalty, work, x] using Nat.mul_le_mul_right v le)
  by_cases y : c.2 = 0
  · have le : rounds a n ≤ c.1 := (rounds_le ha).mpr (by simpa [cover, y] using ok)
    exact Nat.le_trans (Nat.min_le_left ..)
      (by simpa [penalty, work, y] using Nat.mul_le_mul_right u le)
  rw [penalty, ite_eq_left (show 0 < c.1 ∧ 0 < c.2 by omega)]
  rcases Nat.le_total (b*u) (a*v) with cheap | cheap
  · have := density_bound ha cheap ok
    omega
  · have alt : cover b a n c.swap := by simpa [cover, Nat.add_comm] using ok
    have le := density_bound hb cheap alt
    rw [show work v u c.swap = work u v c by simp [work, Nat.add_comm]] at le
    omega

end RCompress.LZ.Exchange
