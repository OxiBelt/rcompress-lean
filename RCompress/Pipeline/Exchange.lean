import RCompress.Pipeline.Waves

/-!
Two independent ways to issue a wave. A wave of the first kind emits up
to a bytes for u units. A wave of the second emits up to b bytes for v.
Each wave has the same cost regardless of tail masking. Costs add, there
is no mode-switch penalty, and capacities and prices are constant within a
copy. Minimize weighted work over all tilings without enumerating the copy.
-/
namespace RCompress.LZ.Exchange

abbrev Counts := Nat × Nat

def cover (a b n : Nat) (c : Counts) : Prop := n ≤ c.1 * a + c.2 * b

def work (u v : Nat) (c : Counts) : Nat := c.1 * u + c.2 * v

/-- Number of waves of capacity b in the smallest equal-capacity exchange. -/
def quota (a b : Nat) := a / Nat.gcd a b

variable {a b n u v : Nat} {c : Counts}

theorem quota_pos (ha : 0 < a) (b : Nat) : 0 < quota a b :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left b ha)

theorem quota_le (a b : Nat) : quota a b ≤ a := Nat.div_le_self ..

theorem exchange_size (a b : Nat) : quota b a * a = quota a b * b := by
  unfold quota
  rw [Nat.gcd_comm b a]
  calc
    _ = b / a.gcd b * (a / a.gcd b * a.gcd b) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    _ = a / a.gcd b * (b / a.gcd b * a.gcd b) := Nat.mul_left_comm ..
    _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]

/-- Least first-mode count if exactly y second-mode slots are available. -/
def topUp (a b n y : Nat) : Counts := (rounds a (n - y*b), y)

theorem topUp_covers (ha : 0 < a) (b n y : Nat) : cover a b n (topUp a b n y) :=
  Nat.sub_le_iff_le_add.mp (capacity ha (n - y*b))

theorem topUp_le (ha : 0 < a) (ok : cover a b n c) :
    (topUp a b n c.2).1 ≤ c.1 :=
  (rounds_le ha).mpr (Nat.sub_le_iff_le_add.mpr ok)

/-- Reduce the second count modulo its exchange quota. Full batches can
    be replaced without increasing work. Mask any remaining excess. -/
theorem exchange (ha : 0 < a) (cheap : quota b a * u ≤ quota a b * v)
    (ok : cover a b n c) :
    ∃ y < quota a b, work u v (topUp a b n y) ≤ work u v c := by
  let k := c.2 / quota a b
  let y := c.2 % quota a b
  have eq : y + quota a b * k = c.2 := Nat.mod_add_div ..
  refine ⟨y, Nat.mod_lt _ (quota_pos ha b), ?_⟩
  have cap : cover a b n (c.1 + quota b a * k, y) := by
    change n ≤ (c.1 + quota b a * k) * a + y*b
    unfold cover at ok
    rw [← eq, Nat.add_mul, Nat.mul_right_comm (quota a b) k b, ← exchange_size] at ok
    rw [Nat.add_mul, Nat.mul_right_comm (quota b a) k a]
    omega
  have le := Nat.mul_le_mul_right u (topUp_le ha cap)
  have swap := Nat.mul_le_mul_right k cheap
  change work u v (topUp a b n y) ≤ c.1*u + c.2*v
  rw [← eq, Nat.add_mul, Nat.mul_right_comm (quota a b) k v]
  change rounds a (n - y*b)*u ≤ (c.1 + quota b a * k)*u at le
  rw [Nat.add_mul, Nat.mul_right_comm (quota b a) k u] at le
  change rounds a (n - y*b)*u + y*v ≤ _
  omega

/-- Compare only one residue class representative per possible remainder.
    An empty choice set is possible only for invalid zero capacity. -/
def choices (a b n : Nat) := (List.range (quota a b)).map (topUp a b n)

def pick (a b n u v : Nat) : Counts :=
  let l := choices a b n
  if h : l ≠ [] then l.minOn (work u v) h else (0,0)

theorem choices_size (a b n : Nat) : (choices a b n).length = quota a b := by
  simp [choices]

theorem choices_ne (ha : 0 < a) (b n : Nat) : choices a b n ≠ [] := by
  intro eq
  have h := choices_size a b n
  rw [eq, List.length_nil] at h
  exact Nat.ne_of_gt (quota_pos ha b) h.symm

theorem pick_covers (ha : 0 < a) (b n u v : Nat) : cover a b n (pick a b n u v) := by
  have mem : pick a b n u v ∈ choices a b n := by
    simp only [pick, dite_eq_left (choices_ne ha b n)]
    exact List.minOn_mem
  obtain ⟨y, _, eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact topUp_covers ha _ _ _

theorem pick_le (ha : 0 < a) (cheap : quota b a * u ≤ quota a b * v)
    (ok : cover a b n c) :
    work u v (pick a b n u v) ≤ work u v c := by
  obtain ⟨y, hy, le⟩ := exchange ha cheap ok
  have mem : topUp a b n y ∈ choices a b n :=
    List.mem_map.mpr ⟨y, List.mem_range.mpr hy, rfl⟩
  simp only [pick, dite_eq_left (choices_ne ha b n)]
  exact Nat.le_trans (List.apply_minOn_le_of_mem mem) le

def optimize (a b n u v : Nat) : Counts :=
  if quota b a * u ≤ quota a b * v then pick a b n u v
  else (pick b a n v u).swap

theorem optimize_covers (ha : 0 < a) (hb : 0 < b) (n u v : Nat) :
    cover a b n (optimize a b n u v) := by
  unfold optimize
  split
  · exact pick_covers ha ..
  · simpa only [cover, Prod.fst_swap, Prod.snd_swap, Nat.add_comm] using pick_covers hb a n v u

theorem optimal (ha : 0 < a) (hb : 0 < b) (ok : cover a b n c) (u v : Nat) :
    work u v (optimize a b n u v) ≤ work u v c := by
  unfold optimize
  split
  next le => exact pick_le ha le ok
  next gt =>
    have alt : cover b a n c.swap := by simpa [cover, Nat.add_comm] using ok
    have e := pick_le hb (Nat.le_of_not_ge gt) alt
    simpa only [work, Prod.fst_swap, Prod.snd_swap, Nat.add_comm] using e

/-- Complete comparison set for all monotone objectives on counts. -/
def allCounts (a b n : Nat) :=
  (List.range (rounds b n + 1)).map (topUp a b n)

theorem allCounts_cover (ha : 0 < a) (hb : 0 < b) (ok : cover a b n c) :
    ∃ t ∈ allCounts a b n, t.1 ≤ c.1 ∧ t.2 ≤ c.2 := by
  by_cases eq : c.2 ≤ rounds b n
  · exact ⟨_, List.mem_map.mpr ⟨c.2, List.mem_range.mpr (by omega), rfl⟩,
      topUp_le ha ok, Nat.le_refl _⟩
  · refine ⟨_, List.mem_map.mpr ⟨rounds b n, List.mem_range.mpr (by omega), rfl⟩, ?_, ?_⟩
    · simp only [topUp, Nat.sub_eq_zero_of_le (capacity hb n)]
      simp [rounds]
    · exact Nat.le_of_not_ge eq

end RCompress.LZ.Exchange
