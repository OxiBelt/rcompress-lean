import RCompress.Pipeline.Exchange

namespace RCompress.LZ.Exchange

inductive Mode where
  | direct
  | indexed
  deriving DecidableEq, Repr, BEq

abbrev Op := Mode × Nat

def cap (a b : Nat) : Mode → Nat
  | .direct => a
  | .indexed => b

def Legal (a b : Nat) (op : Op) : Prop :=
  0 < op.2 ∧ op.2 ≤ cap a b op.1

def Tiling (a b n : Nat) (ops : List Op) : Prop :=
  (ops.map Prod.snd).sum = n ∧ ∀ op ∈ ops, Legal a b op

def count : List Op → Counts
  | [] => (0,0)
  | (.direct, _) :: ops =>
    let c := count ops
    (c.1 + 1, c.2)
  | (.indexed, _) :: ops =>
    let c := count ops
    (c.1, c.2 + 1)

variable {h : Bytes} {a b n d w : Nat} {ops : List Op} {c : Counts}

theorem Tiling.covers (ok : Tiling a b n ops) : cover a b n (count ops) := by
  obtain ⟨rfl, valid⟩ := ok
  induction ops with
  | nil => exact Nat.zero_le _
  | cons op ops ih =>
    have tail := ih fun x hx => valid x (List.mem_cons_of_mem _ hx)
    have top := (valid op (List.mem_cons_self ..)).2
    obtain ⟨_|_, k⟩ := op <;>
      simp only [cover, List.map_cons, List.sum_cons, count, Nat.succ_mul, cap] at * <;> omega

theorem Tiling.append {m : Nat} {xs ys : List Op} (x : Tiling a b n xs) (y : Tiling a b m ys) :
    Tiling a b (n + m) (xs ++ ys) := by
  refine ⟨by rw [List.map_append, List.sum_append, x.1, y.1], ?_⟩
  intro op mem
  exact (List.mem_append.mp mem).elim (x.2 op) (y.2 op)

def group (mode : Mode) (width n : Nat) : List Op :=
  (schedule width n).map (mode, ·)

theorem group_valid (mode : Mode) (pos : 0 < cap a b mode) (n : Nat) :
    Tiling a b n (group mode (cap a b mode) n) := by
  refine ⟨by simp [group, Function.comp_def, schedule_sum], ?_⟩
  intro op mem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  exact (schedule_valid pos _).2 k hk

/-- Use direct waves first, then rebase any indexed waves at the new
    history. Unnecessary slots in a capacity cover are discarded. -/
def render (a b n : Nat) (c : Counts) : List Op :=
  group .direct a (min n (c.1*a)) ++ group .indexed b (n - c.1*a)

theorem render_valid (ha : 0 < a) (hb : 0 < b) (n : Nat) (c : Counts) :
    Tiling a b n (render a b n c) := by
  have t := (group_valid (a := a) (b := b) .direct ha (min n (c.1*a))).append
    (group_valid .indexed hb (n - c.1*a))
  rwa [show min n (c.1*a) + (n-c.1*a) = n by omega] at t

theorem count_groups (xs ys : List Nat) :
    count (xs.map (Mode.direct, ·) ++ ys.map (Mode.indexed, ·)) = (xs.length, ys.length) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp [count] at ih ⊢; simp [ih]
  | cons _ _ ih => simp [count, ih]

theorem render_counts (ha : 0 < a) (hb : 0 < b) (ok : cover a b n c) :
    (count (render a b n c)).1 ≤ c.1 ∧ (count (render a b n c)).2 ≤ c.2 := by
  unfold render group
  rw [count_groups, schedule_length ha, schedule_length hb]
  exact ⟨(rounds_le ha).mpr (Nat.min_le_right ..), (rounds_le hb).mpr (Nat.sub_le_iff_le_add'.mpr ok)⟩

def synthesize (a b n u v : Nat) := render a b n (optimize a b n u v)

theorem synthesis_exact (ha : 0 < a) (hb : 0 < b) (n u v : Nat) :
    work u v (count (synthesize a b n u v)) = work u v (optimize a b n u v) := by
  have ok := optimize_covers ha hb n u v
  obtain ⟨l, r⟩ := render_counts ha hb ok
  exact Nat.le_antisymm (Nat.add_le_add (Nat.mul_le_mul_right u l) (Nat.mul_le_mul_right v r))
    (optimal ha hb (render_valid ha hb n _).covers u v)

theorem synthesis_optimal (ha : 0 < a) (hb : 0 < b) (ok : Tiling a b n ops) (u v : Nat) :
    work u v (count (synthesize a b n u v)) ≤ work u v (count ops) := by
  rw [synthesis_exact ha hb]
  exact optimal ha hb ok.covers u v

def issue (h : Bytes) (d : Nat) : Op → Bytes
  | (.direct, k) => directWave h d k
  | (.indexed, k) => periodic h d k

def execute (h : Bytes) (d : Nat) : List Op → Bytes
  | [] => []
  | op :: ops =>
    let a := issue h d op
    a ++ execute (h ++ a) d ops

theorem issue_len (h : Bytes) (d : Nat) (op : Op) :
    (issue h d op).length = op.2 := by
  obtain ⟨_|_, _⟩ := op <;> simp [issue, directWave]

theorem execute_len (h : Bytes) (d : Nat) (ops : List Op) :
    (execute h d ops).length = (ops.map Prod.snd).sum := by
  induction ops generalizing h <;> simp [execute, issue_len, *]

theorem execute_spec (hd : 0 < d) (hv : d ≤ h.length) (ok : Tiling (min d w) w n ops) :
    Copy h d (execute h d ops) := by
  obtain ⟨rfl, valid⟩ := ok
  induction ops generalizing h with
  | nil => exact ⟨hd, hv, by simp [execute]⟩
  | cons op ops ih =>
    rw [execute]
    apply Copy.append
    · have lim := (valid op (List.mem_cons_self ..)).2
      obtain ⟨_|_, k⟩ := op
      · exact direct_wave_spec hd hv (Nat.le_trans lim (Nat.min_le_left ..))
      · exact periodic_spec hd hv
    · exact ih (by rw [List.length_append]; omega) fun x hx => valid x (List.mem_cons_of_mem _ hx)

theorem synthesized_eq_scalar (hd : 0 < d) (hv : d ≤ h.length) (hw : 0 < w) (n u v : Nat) :
    execute h d (synthesize (min d w) w n u v) = scalar h d n := by
  have ok : Tiling (min d w) w n (synthesize (min d w) w n u v) :=
    render_valid (by omega) hw n _
  simpa only [execute_len, ok.1] using (execute_spec hd hv ok).unique

theorem strict_improvement :
    let u := 2
    let v := 3
    let cost := work u v (count (synthesize 2 4 5 u v))
    cost = 5 ∧ cost < rounds 2 5 * u ∧ cost < rounds 4 5 * v := by
  decide +kernel

/-- Every length 4t+1 with t positive witnesses a strict gain. Even the
    best uniform mode needs at least one more work unit. -/
theorem strict_family (t : Nat) (ht : 0 < t) :
    let n := 4*t + 1
    let cost := work 2 3 (count (synthesize 2 4 n 2 3))
    cost = 3*t + 2 ∧ cost < rounds 2 n * 2 ∧ cost < rounds 4 n * 3 := by
  let n := 4*t + 1
  have h₂ : 0 < 2 := by decide
  have h₄ : 0 < 4 := by decide
  have upper := optimal h₂ h₄ (n := n) (c := (1,t)) (by unfold cover; dsimp [n]; omega) 2 3
  have lower := optimize_covers h₂ h₄ n 2 3
  have direct := capacity h₂ n
  have gather := capacity h₄ n
  simp only [synthesis_exact h₂ h₄]
  unfold work at upper ⊢
  unfold cover at lower
  dsimp [n] at *
  omega

end RCompress.LZ.Exchange
