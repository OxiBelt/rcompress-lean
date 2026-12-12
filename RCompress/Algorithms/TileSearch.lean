import RCompress.Algorithms.TileExact

namespace RCompress.Brotli.Uniform.Tile

/-- For a given period a partial last instruction specifies its insert
    count uniquely. For a complete period choose the smallest insert
    count possible under the nine-byte limit on a zero-bit copy. -/
def atPeriod (n p : Nat) : Option Tile :=
  let r := n%p
  let i := if r = 0 then max 1 (p-9) else r
  let t := Tile.mk i (p-i)
  if t.Valid ∧ t.span = p then some t else none

def feasible (t : Tile) (n : Nat) := t.Valid ∧ t.fits n = true

instance (t : Tile) (n : Nat) : Decidable (t.feasible n) := by unfold feasible;infer_instance

variable {n p k : Nat} {t u : Tile}

theorem period_sound (hit : atPeriod n p = some t) : t.feasible n ∧ t.span = p := by
  let i := if n%p = 0 then max 1 (p-9) else n%p
  let u := Tile.mk i (p-i)
  change (if u.Valid ∧ u.span = p then some u else none) = some t at hit
  split at hit
  next guard =>
    rw [← Option.some.inj hit]
    refine ⟨⟨guard.1,?_⟩,guard.2⟩
    rw [fits,guard.2,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
    change n%p = 0 ∨ n%p = i
    unfold i
    split <;> simp_all
  next => contradiction

theorem representative (ok : t.feasible n) :
    ∃ u, atPeriod n t.span = some u ∧ u.i ≤ t.i := by
  obtain ⟨valid,fit⟩ := ok
  unfold Valid at valid
  simp only [fits,Bool.or_eq_true,beq_iff_eq,span] at fit
  let i := if n%t.span = 0 then max 1 (t.span-9) else n%t.span
  let u := Tile.mk i (t.span-i)
  have all : (u.Valid ∧ u.span = t.span) ∧ u.i ≤ t.i := by
    simp only [u,i,Valid,span]
    by_cases z : n%(t.i+t.j) = 0 <;> simp only [z,↓reduceIte] <;> omega
  exact ⟨u,ite_eq_left all.1,all.2⟩

theorem count_le (ok : t.Valid) : t.count n ≤ k ↔ n ≤ k*t.span := by
  have pos : 0 < t.span := by unfold span;unfold Valid at ok;omega
  have eq := Nat.div_add_mod n t.span
  unfold count
  split
  next zero =>
    rw [zero,Nat.add_zero] at eq
    simp only [Nat.add_zero]
    constructor
    · intro bound
      rw [← eq,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ bound
    · intro bound
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [eq,Nat.mul_comm]
      exact bound
  next nz =>
    rw [Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul pos]
    refine ⟨Nat.le_of_lt,fun upper => Nat.lt_of_le_of_ne upper ?_⟩
    intro same
    rw [same,Nat.mul_mod_left] at nz
    exact nz rfl

theorem count_mono (a : t.Valid) (b : u.Valid) (le : t.span ≤ u.span) (len : Nat) :
    u.count len ≤ t.count len :=
  (count_le b).mpr (Nat.le_trans ((count_le a).mp (Nat.le_refl _)) (Nat.mul_le_mul_left _ le))

def search (n : Nat) : Nat → Option Tile
  | 0 => none
  | k+1 => match atPeriod n (k+3) with
    | some x => some x
    | none => search n k

theorem absent (miss : search n k = none) (ok : t.feasible n) : k+2 < t.span := by
  induction k with
  | zero =>
    have := ok.1
    unfold Valid at this
    unfold span
    omega
  | succ k ih =>
    rw [search] at miss
    split at miss
    next => contradiction
    next none =>
      have lower := ih miss
      obtain ⟨a,h,_⟩ := representative ok
      have : t.span ≠ k+3 := by intro e;rw [e,none] at h;contradiction
      omega

theorem maximum (hit : search n k = some t) : t.feasible n ∧ t.span ≤ k+2 ∧
    ∀ a : Tile, a.feasible n → a.span ≤ k+2 → a.span ≤ t.span := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [search] at hit
    split at hit
    next first =>
      cases hit
      obtain ⟨ok,eq⟩ := period_sound first
      exact ⟨ok,by omega,by intros;omega⟩
    next miss =>
      obtain ⟨ok,le,maximal⟩ := ih hit
      refine ⟨ok,by omega,?_⟩
      intro a feasible bound
      obtain ⟨b,h,_⟩ := representative feasible
      have : a.span ≠ k+3 := by intro e;rw [e,miss] at h; contradiction
      exact maximal a feasible (by omega)

def best (n : Nat) := search n 12

theorem span_bound (ok : t.Valid) : 3 ≤ t.span ∧ t.span ≤ 14 := by
  unfold Valid at ok;unfold span;omega

theorem best_exact : best n = none ↔ ¬∃ t : Tile, t.feasible n := by
  constructor
  · rintro miss ⟨a,h⟩
    have lt := absent (show search n 12 = none from miss) h
    have := span_bound h.1
    omega
  · intro impossible
    cases e : best n with
    | none => rfl
    | some a => exact False.elim (impossible ⟨a,(maximum e).1⟩)

theorem best_optimal (hit : best n = some t) : t.feasible n ∧
    ∀ a : Tile, a.Valid → ∀ c, a.Covers n c → t.count n ≤ c := by
  obtain ⟨ok,_,goal⟩ := maximum hit
  refine ⟨ok,?_⟩
  intro a valid c cov
  obtain ⟨yes,rfl⟩ := (covers_iff valid).mp cov
  exact count_mono valid ok.1 (goal a ⟨valid,yes⟩ (span_bound valid).2) _

def shortest (b : UInt8) (n : Nat) := match best n with
  | some t => t.emit b n
  | none => fill b n

theorem shortest_candidate : Candidate shortest := by
  intro ctx src b n lo hi
  unfold shortest
  split
  next h =>
    have ok := (best_optimal h).1
    exact emit_spec ok.1 ok.2 _ _ _ lo hi
  next => exact fill_spec _ _ _ lo hi

theorem no_longer (b : UInt8) (n : Nat) :
    (shortest b n).length ≤ (fill b n).length := by
  unfold shortest
  split
  · rw [emit_size,fill_size,extra]
    split <;> try omega
    split <;> omega
  · exact Nat.le_refl _

theorem byte_optimal (ok : t.feasible n) (b : UInt8) :
    (shortest b n).length ≤ (t.emit b n).length := by
  unfold shortest
  split
  · rw [emit_size,emit_size]
    exact Nat.le_refl _
  next miss => exact False.elim (best_exact.mp miss ⟨_,ok⟩)

end RCompress.Brotli.Uniform.Tile
