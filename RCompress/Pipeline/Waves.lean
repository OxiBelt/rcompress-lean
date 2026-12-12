import RCompress.Algorithms.Periodic

/-!
Two execution models. Direct waves read only previously committed bytes
at the literal backward offset. Periodic waves may read the root of each
dependency chain via indexed gather. Both emit consecutive active lanes.
-/
namespace RCompress.LZ

variable {h a b : Bytes} {n d w r : Nat} {ks : List Nat}

def Plan (w n : Nat) (ks : List Nat) : Prop :=
  ks.sum = n ∧ ∀ k ∈ ks, 0 < k ∧ k ≤ w

theorem schedule_valid (hw : 0 < w) (n : Nat) : Plan w n (schedule w n) := by
  refine ⟨schedule_sum .., ?_⟩
  rw [schedule]
  split
  next => simp
  next hn =>
    intro k mem
    rcases List.mem_cons.mp mem with eq | tail
    · omega
    · exact (schedule_valid hw _).2 _ tail
termination_by n
decreasing_by omega

def rounds (w n : Nat) : Nat := if n = 0 then 0 else (n - 1) / w + 1

theorem rounds_le (hw : 0 < w) : rounds w n ≤ r ↔ n ≤ r * w := by
  by_cases e : n = 0
  · simp [rounds, e]
  · rw [rounds, ite_eq_right e, ← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul hw]
    omega

theorem capacity (hw : 0 < w) (n : Nat) : n ≤ rounds w n * w :=
  (rounds_le hw).mp (Nat.le_refl _)

theorem rounds_step (hw : 0 < w) (hn : 0 < n) :
    rounds w n = rounds w (n - min n w) + 1 := by
  apply Nat.le_antisymm
  · rw [rounds_le hw, Nat.succ_mul]
    have := capacity hw (n - min n w)
    omega
  · have pos : 0 < rounds w n := by simp [rounds, Nat.ne_of_gt hn]
    have le : rounds w (n - min n w) ≤ rounds w n - 1 := by
      rw [rounds_le hw, Nat.sub_mul, Nat.one_mul]
      have := capacity hw n
      omega
    omega

theorem schedule_length (hw : 0 < w) (n : Nat) : (schedule w n).length = rounds w n := by
  rw [schedule]
  split
  next e => simp [e, rounds]
  next ne =>
    rw [List.length_cons, schedule_length hw, rounds_step hw (show 0 < n by omega),
      Nat.max_eq_right hw]
termination_by n
decreasing_by omega

theorem Plan.minimal (hw : 0 < w) (ok : Plan w n ks) : rounds w n ≤ ks.length := by
  rw [rounds_le hw, ← ok.1]
  obtain ⟨rfl, bounds⟩ := ok
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have b := (bounds k (by simp)).2
    have rest := ih fun i hi => bounds i (by simp [hi])
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem rounds_antitone {v : Nat} (hv : 0 < v) (le : v ≤ w) :
    rounds w n ≤ rounds v n :=
  (rounds_le (Nat.lt_of_lt_of_le hv le)).mpr
    (Nat.le_trans (capacity hv n) (Nat.mul_le_mul_left _ le))

theorem gather_rounds_le_direct (hd : 0 < d) (hw : 0 < w) (n : Nat) :
    rounds w n ≤ rounds (min d w) n :=
  rounds_antitone (by omega) (Nat.min_le_right ..)

theorem Copy.append (left : Copy h d a) (right : Copy (h ++ a) d b) : Copy h d (a ++ b) := by
  obtain ⟨hd, hv, read⟩ := left
  refine ⟨hd, hv, ?_⟩
  intro i hi
  rw [List.length_append] at hi
  rw [← List.append_assoc]
  by_cases early : i < a.length
  · rw [List.getElem?_append_left early, read i early,
      List.getElem?_append_left (show h.length - d + i < (h ++ a).length by
        rw [List.length_append]; omega)]
  · have e := right.2.2 (i - a.length) (by omega)
    rw [List.length_append, show h.length + a.length - d + (i - a.length) =
        h.length - d + i by omega] at e
    rwa [List.getElem?_append_right (by omega)]

def directWave (h : Bytes) (d k : Nat) : Bytes :=
  (List.range k).map fun i => h[h.length - d + i]?.getD 0

theorem direct_wave_spec (hd : 0 < d) (hv : d ≤ h.length) (limit : n ≤ d) :
    Copy h d (directWave h d n) := by
  have eq : directWave h d n = periodic h d n := by
    unfold directWave periodic
    rw [List.map_inj_left]
    intro i hi
    have lt := Nat.lt_of_lt_of_le (List.mem_range.mp hi) limit
    simp [lane, origin, Nat.mod_eq_of_lt lt]
  rw [eq]
  exact periodic_spec hd hv

def direct (h : Bytes) (d : Nat) : List Nat → Bytes
  | [] => []
  | k :: ks =>
    let a := directWave h d k
    a ++ direct (h ++ a) d ks

@[simp] theorem direct_length (h : Bytes) (d : Nat) (ks : List Nat) :
    (direct h d ks).length = ks.sum := by
  induction ks generalizing h <;> simp [direct, directWave, *]

theorem direct_spec (hd : 0 < d) (hv : d ≤ h.length) (ok : Plan (min d w) n ks) :
    Copy h d (direct h d ks) := by
  induction ks generalizing h n with
  | nil => exact ⟨hd, hv, fun i hi => by simp [direct] at hi⟩
  | cons k ks ih =>
    have lim := (ok.2 k (by simp)).2
    rw [direct]
    apply Copy.append (direct_wave_spec hd hv (by omega))
    exact ih (n := ks.sum) (by rw [List.length_append]; omega)
      ⟨rfl, fun i hi => ok.2 i (by simp [hi])⟩

theorem direct_eq_scalar (hd : 0 < d) (hv : d ≤ h.length) (hw : 0 < w) :
    direct h d (schedule (min d w) n) = scalar h d n := by
  have ok := schedule_valid (w := min d w) (by omega) n
  simpa only [direct_length, ok.1] using (direct_spec hd hv ok).unique

end RCompress.LZ
