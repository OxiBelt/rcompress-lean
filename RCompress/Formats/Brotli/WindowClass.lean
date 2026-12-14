import RCompress.Formats.Brotli.WindowFloor

namespace RCompress.Brotli.Resize

def maximum (a : Window) := if a.large then 62 else 24
def last (a : Window) := min (maximum a) (a.bits+1)
def count (a : Window) := last a - 9

/-- A fixed-window summary for every prospective window in the
    same distance-alphabet mode. One extra class can pin the source. -/
def label (a : Window) (n : Nat) := min (last a) (exponent n) - 10

def answers (a : Window) (i : Nat) (b : Window) :=
  if a.bits < 10+i then decide (b.bits = a.bits) else decide (10+i ≤ b.bits)

variable {shared : Bool} {a b : Window} {n k : Nat} {ss : List Site}

theorem range (ok : a.Valid shared) : 10 ≤ a.bits ∧ a.bits ≤ last a ∧ last a ≤ maximum a := by
  have high : a.bits ≤ maximum a := by
    have := ok.2
    unfold maximum
    cases e : a.large <;> simp [e] at this ⊢ <;> omega
  exact ⟨ok.1,Nat.le_min.mpr ⟨high,Nat.le_succ _⟩,Nat.min_le_left ..⟩

theorem extent (ok : a.Valid shared) :
    1 ≤ count a ∧ count a ≤ (if a.large then 53 else 15) := by
  have := range ok
  unfold count maximum at *
  cases h : a.large <;> simp [h] at this ⊢ <;> omega

theorem room (ok : a.Valid shared) (n : Nat) : label a n < count a := by
  have := range ok
  unfold count label
  omega

theorem governs (old : a.Valid shared) (target : b.Valid shared)
    (sameMode : b.large = a.large) :
    answers a (label a (bound ss)) b = true ↔ Stable k a.size b.size ss := by
  have := range old
  have hi := range target
  rw [show maximum b = maximum a by simp [maximum,sameMode]] at hi
  have step := exponent_iff old (n := bound ss)
  have low : 10 ≤ exponent (bound ss) := Nat.le_max_left ..
  rw [all old target,answers]
  have targetBound := Nat.le_trans hi.2.1 hi.2.2
  split <;> rw [decide_eq_true_eq] <;> split <;> unfold label last at * <;> omega

theorem mono {x y : Nat} (le : x ≤ y) : exponent x ≤ exponent y := by
  have h : (x+15).log2 ≤ (y+15).log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  unfold exponent
  omega

theorem combine (a : Window) (x y : Nat) :
    label a (max x y) = max (label a x) (label a y) := by
  rcases Nat.le_total x y with le|le
  · rw [Nat.max_eq_right le]
    have := mono le
    unfold label;omega
  · rw [Nat.max_eq_left le]
    have := mono le
    unfold label;omega

theorem merge (a : Window) (xs ys : List Site) :
    label a (bound (xs ++ ys)) = max (label a (bound xs)) (label a (bound ys)) := by
  rw [append,combine]

theorem saturated (a : Window) {n : Nat} (hit : label a n + 1 = count a) (old : a.Valid shared)
    (m : Nat) : label a (max n m) = label a n := by
  have := room old m
  rw [combine,Nat.max_eq_left (by omega)]

end RCompress.Brotli.Resize
