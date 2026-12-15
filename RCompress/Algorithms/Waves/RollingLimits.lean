import RCompress.Algorithms.Waves.WaveLimits

namespace RCompress.LZ.Wave.Local

/-- Relative distance to an internal source, saturated at the largest
    issue width. Reaching zero is an external or literal source. -/
def lag (w t p : Nat) := if p = 0 then w else min w (t-p)

def distance (xs : List Op) (w j t : Nat) := lag w t (ancestor xs (2^j) t)

theorem high (w t p : Nat) : lag w t p ≤ w := by
  unfold lag;split <;> omega

theorem decode (w t p : Nat) : t-lag w t p = max (t-w) (min p t) := by
  unfold lag;split <;> omega

theorem compose (w t p q : Nat) (old : q ≤ p) (here : p ≤ t) :
    lag w t q = min w (lag w t p + lag w p q) := by
  by_cases zero : p = 0
  · subst p
    have eq : q = 0 := Nat.eq_zero_of_le_zero old
    simp [lag,eq]
  · by_cases done : q = 0
    · simp only [lag,zero,done,↓reduceIte]
      omega
    · simp only [lag,zero,done,↓reduceIte];omega

theorem power (xs : List Op) (w j t : Nat) :
    distance xs w (j+1) t =
      min w (distance xs w j t + distance xs w j (ancestor xs (2^j) t)) := by
  unfold distance
  rw [Nat.pow_succ,Nat.mul_two,Wave.add]
  exact compose _ _ _ _ (within ..) (within ..)

theorem read (xs : List Op) (w j t : Nat) :
    t-distance xs w j t = max (t-w) (ancestor xs (2^j) t) := by
  rw [distance,decode,Nat.min_eq_left (within ..)]

theorem take (xs : List Op) (w j : Nat) {t e : Nat} (ok : t ≤ e) :
    distance (xs.take e) w j t = distance xs w j t := by
  rw [distance,ancestor_take _ _ ok];rfl

variable {h v : Bytes} {xs : List Op} {t : Nat}

theorem descent (ok : execute h xs = some v) (fit : t ≤ xs.length) (k : Nat) :
    ancestor xs k t ≤ t-k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [ancestor]
    by_cases endAt : ancestor xs k t = 0
    · rw [endAt,parent];omega
    · have := parent_lt (i := ancestor xs k t) ok (by omega) (by omega)
      omega

theorem range (ok : execute h xs = some v) (fit : t ≤ xs.length) (w j : Nat) :
    min w (2^j) ≤ distance xs w j t ∧ distance xs w j t ≤ w := by
  have := descent ok fit (2^j)
  unfold distance lag;split <;> omega

def raw (w used : Nat) : Op → Nat
  | .byte _ => w
  | .back d => if d ≤ used then min w d else w

theorem initial (w : Nat) {x : Op} {e : Nat} (atE : xs[e]? = some x) :
    raw w e x = distance xs w 0 (e+1) := by
  change _ = lag _ _ (parent xs (e+1))
  rw [parent,atE]
  cases x with
  | byte => rfl
  | back d =>
    simp only [raw,lag]
    split <;> split <;> omega

end RCompress.LZ.Wave.Local

namespace RCompress.LZ.Wave.Local

/-- At depth j an internal jump covers at least 2^j positions.
    A second such jump is relevant only if their sum stays below w. -/
def horizon (w j : Nat) :=
  if 2^(j+1) < w then w-2^j-1 else 0

def uses (w j d : Nat) := 2^j ≤ d ∧ d ≤ horizon w j

instance (w j d : Nat) : Decidable (uses w j d) := by unfold uses;infer_instance

def advance (w j d : Nat) (earlier : Nat → Nat) :=
  if uses w j d then min w (d+earlier d) else w

theorem useful (w j d : Nat) : uses w j d ↔ 2^j ≤ d ∧ d+2^j < w := by
  unfold uses horizon
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  rw [Nat.pow_succ];split <;> omega

theorem address {w t p : Nat} (known : p ≤ t) (live : lag w t p < w) :
    0 < p ∧ t-lag w t p = p ∧ lag w t p < t := by
  unfold lag at live ⊢
  split at live <;> simp_all <;> omega

theorem update {xs : List Op} {h v : Bytes} (ok : execute h xs = some v)
    (w j : Nat) {t : Nat} (fit : t ≤ xs.length) (old : Nat → Nat)
    (previous : ∀ d, uses w j d → d < t → old d = distance xs w j (t-d)) :
    advance w j (distance xs w j t) old = distance xs w (j+1) t := by
  rw [power,advance]
  have low := (range ok fit w j).1
  have bound := within xs (2^j) t
  split
  next use =>
    have ⟨_,eq,small⟩ := address (w := w) bound (by
      change distance xs w j t < w
      exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) ((useful ..).mp use).2)
    rw [previous _ use small]
    change t-distance xs w j t = _ at eq
    rw [eq]
  next no =>
    have other := (range ok (Nat.le_trans bound fit) w j).1
    rw [useful] at no
    omega

theorem cappedStart (w e : Nat) (x : Op) :
    raw w (min (w-1) e) x = raw w e x := by
  cases x with
  | byte => rfl
  | back d => rw [raw,raw];split <;> split <;> omega

end RCompress.LZ.Wave.Local
