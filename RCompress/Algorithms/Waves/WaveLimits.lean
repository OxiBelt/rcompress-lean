import RCompress.Algorithms.Waves.WaveExecution

namespace RCompress.LZ.Wave

def slice (xs : List Op) (i j : Nat) := (xs.take j).drop i

theorem parent_take {i j : Nat} (xs : List Op) (fit : i ≤ j) :
    parent (xs.take j) i = parent xs i := by
  cases i with
  | zero => rfl
  | succ i => rw [parent,parent,List.getElem?_take,ite_eq_left (show i < j from fit)]

theorem ancestor_take {i j : Nat} (xs : List Op) (k : Nat) (fit : i ≤ j) :
    ancestor (xs.take j) k i = ancestor xs k i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ancestor,ih,parent_take _ (Nat.le_trans (within ..) fit),ancestor]

theorem parent_drop (xs : List Op) (s i : Nat) :
    parent (xs.drop s) (i-s) = parent xs i - s := by
  by_cases early : i ≤ s
  · have le := parent_le xs i
    rw [Nat.sub_eq_zero_of_le early,parent];omega
  · obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ i by omega)
    subst i
    rw [show s+1+j-s = j+1 by omega,show s+1+j = s+j+1 by omega,
      parent,parent,List.getElem?_drop]
    rcases xs[s+j]? with _ | (_|_) <;> dsimp only <;> omega

theorem ancestor_drop (xs : List Op) (s k i : Nat) :
    ancestor (xs.drop s) k (i-s) = ancestor xs k i - s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ancestor,ih,parent_drop,ancestor]

theorem restricted (xs : List Op) (k s : Nat) {i j : Nat} (fit : i ≤ j) :
    ancestor (slice xs s j) k (i-s) = ancestor xs k i - s := by
  rw [slice,ancestor_drop,ancestor_take xs k fit]

theorem sizeOfSlice (xs : List Op) (s : Nat) {e : Nat} (valid : e ≤ xs.length) :
    (slice xs s e).length = e-s := by
  rw [slice,List.length_drop,List.length_take,Nat.min_eq_left valid]

theorem range_iff (xs : List Op) (s k : Nat) {e : Nat} (valid : e ≤ xs.length) :
    Resolved (slice xs s e) k ↔ ∀ t, t ≤ e → ancestor xs k t ≤ s := by
  rw [Resolved,sizeOfSlice _ _ valid]
  constructor
  · intro all t le
    have hit := all (t-s) (by omega)
    rw [restricted _ _ _ le] at hit
    omega
  · intro all t le
    by_cases start : s ≤ e
    · have fit : t+s ≤ e := by omega
      have eq := restricted xs k s fit
      have := all _ fit
      rw [Nat.add_sub_cancel] at eq
      omega
    · rw [show t = 0 by omega,zero]

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

/-- Maximum predecessor after k serial hops, among positions through e. -/
def high (xs : List Op) (k : Nat) : Nat → Nat
  | 0 => 0
  | e+1 => max (high xs k e) (ancestor xs k (e+1))

def earliest (xs : List Op) (m : Mode) (e : Nat) :=
  max (e-m.width) (high xs (2^m.stages) e)

variable {xs : List Op} {s e n k : Nat} {m : Mode}

theorem high_iff : high xs k e ≤ s ↔ ∀ i, i ≤ e → ancestor xs k i ≤ s := by
  induction e with
  | zero =>
    refine ⟨?_,fun _ => Nat.zero_le _⟩
    rintro _ i small
    rw [Nat.eq_zero_of_le_zero small,zero];omega
  | succ e ih =>
    rw [high,Nat.max_le,ih]
    constructor
    · rintro ⟨past,now⟩ i le
      by_cases old : i ≤ e
      · exact past _ old
      · rw [show i = e+1 by omega];exact now
    · intro h
      exact ⟨fun i l => h i (by omega),h _ (Nat.le_refl _)⟩

theorem capped (xs : List Op) (m : Mode) (e : Nat) : earliest xs m e ≤ e := by
  rw [earliest,Nat.max_le,high_iff]
  exact ⟨Nat.sub_le ..,fun i le => Nat.le_trans (within ..) le⟩

theorem interval (ok : e ≤ xs.length) :
    Allows m (slice xs s e) ↔ earliest xs m e ≤ s ∧ s < e := by
  rw [Allows,sizeOfSlice xs s ok,range_iff xs s _ ok,earliest,Nat.max_le,high_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨by omega,c⟩,by omega⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨by omega,by omega,b⟩⟩

theorem monotone (xs : List Op) (m : Mode) (le : e ≤ n) :
    earliest xs m e ≤ earliest xs m n := by
  rw [earliest,earliest]
  have earlier : high xs (2^m.stages) e ≤ high xs (2^m.stages) n :=
    high_iff.mpr fun i h => high_iff.mp (Nat.le_refl _) i (Nat.le_trans h le)
  omega

theorem grow (xs : List Op) (m : Mode) (e : Nat) :
    earliest xs m (e+1) =
    max (earliest xs m e) (max (e+1-m.width) (ancestor xs (2^m.stages) (e+1))) := by
  rw [earliest,earliest,high];omega

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {h v : Bytes} {xs : List Op} {i e s a b k : Nat} {m : Mode}

theorem smaller (endOk : b ≤ xs.length) (ok : Allows m (slice xs a b))
    (first : a ≤ s) (live : s < e) (last : e ≤ b) :
    Allows m (slice xs s e) := by
  have low := ((interval endOk).mp ok).1
  exact (interval (Nat.le_trans last endOk)).mpr
    ⟨Nat.le_trans (monotone xs m last) (Nat.le_trans low first),live⟩

theorem parent_lt (run : execute h xs = some v) (pos : 0 < i) (fit : i ≤ xs.length) :
    parent xs i < i := by
  cases i with
  | zero => omega
  | succ i =>
    have small := declines (description run) (a := .lane i) (by rw [count];exact fit)
    rw [step_address,Cell.address] at small
    omega

theorem prior (run : execute h xs = some v) (cap : 0 < m.width)
    (pos : 0 < e) (fit : e ≤ xs.length) : earliest xs m e < e := by
  have bounded : high xs (2^m.stages) e ≤ e-1 := by
    rw [high_iff]
    intro i le
    cases i with
    | zero => rw [zero];omega
    | succ i =>
      have lt := parent_lt run (show 0 < i+1 by omega) (Nat.le_trans le fit)
      have steps := more xs (show 1 ≤ 2^m.stages from Nat.pow_pos (by decide)) (i+1)
      change _ ≤ parent xs (i+1) at steps
      omega
  rw [earliest];omega

theorem stage_order {cheap rich : Mode}
    (width : cheap.width ≤ rich.width) (depth : cheap.stages ≤ rich.stages)
    (xs : List Op) (e : Nat) : earliest xs rich e ≤ earliest xs cheap e := by
  have h : high xs (2^rich.stages) e ≤ high xs (2^cheap.stages) e := by
    rw [high_iff]
    intro i le
    exact Nat.le_trans (more xs (Nat.pow_le_pow_right (by decide) depth) i)
      (high_iff.mp (Nat.le_refl _) i le)
  rw [earliest,earliest];omega

theorem zeroWidth (xs : List Op) (e : Nat) (m : Mode) (eq : m.width = 0) :
    earliest xs m e = e := by
  have := capped xs m e
  rw [earliest,eq] at this ⊢
  omega

end RCompress.LZ.Wave
