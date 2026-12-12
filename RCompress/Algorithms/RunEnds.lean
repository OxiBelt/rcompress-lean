import RCompress.Algorithms.HashIndex

/-! A match extending beyond the first run must agree on the location
    and value of the first change. A single backwards pass computes
    all run lengths, including at the end of the array. -/
namespace RCompress.LZ.RunEnds

def count (a : Buffer) (i : Nat) :=
  if i < a.size then lcp a i (i+1) (a.size-(i+1)) + 1 else 0

variable {a : Buffer} {i j n k : Nat}

theorem covers : n+1 ≤ count a i ↔ i+n < a.size ∧ Agrees a i (i+1) n := by
  unfold count
  split
  · rw [Nat.succ_le_succ_iff,lcp_iff]
    exact and_congr_left_iff.mpr (fun _ => by omega)
  · exact iff_of_false (by omega) (fun ⟨_,_⟩ => by omega)

theorem region (live : i < a.size) : 1 ≤ count a i ∧ i+count a i ≤ a.size := by
  have := (lcp_ok a i (i+1) (a.size-(i+1))).1
  rw [count,ite_eq_left live]
  omega

theorem transfer (equal : Agrees a i j n) (fits : j+n ≤ a.size) (span : k < n)
    (long : k+1 ≤ count a i) : k+1 ≤ count a j := by
  have run := (covers.mp long).2
  refine covers.mpr ⟨by omega,?_⟩
  intro t bound
  rw [← equal _ (by omega : t < n),show j+1+t = j+(t+1) by omega,
    ← equal _ (by omega : t+1 < n),run _ bound]
  rw [Nat.add_assoc,Nat.add_comm 1 t]

theorem change (equal : Agrees a i j n) (left : i+n ≤ a.size) (right : j+n ≤ a.size)
    (long : count a i < n) :
    count a j = count a i ∧ a[j+count a j]? = a[i+count a i]? := by
  have aPos := (region (a := a) (i := i) (by omega)).1
  have le : count a i ≤ count a j := by
    obtain ⟨r,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show count a i ≠ 0 by omega)
    rw [eq]
    exact transfer equal right (by omega) (by omega)
  have rev : Agrees a j i n := fun t lt => (equal t lt).symm
  have eq : count a j = count a i := by
    by_cases more : count a i+1 ≤ count a j
    · have := transfer rev left long more;omega
    · omega
  exact ⟨eq,by rw [eq];exact (equal _ long).symm⟩

theorem recurrence (live : i < a.size) :
    count a i = if a[i]? = a[i+1]? then count a (i+1) + 1 else 1 := by
  by_cases next : i+1 < a.size
  · rw [count,ite_eq_left live,count,ite_eq_left next,
      show a.size-(i+1) = a.size-(i+1+1)+1 by omega,lcp]
    split <;> rfl
  · have diff : a[i]? ≠ a[i+1]? := by
      rw [Array.getElem?_eq_getElem live,Array.getElem?_eq_none (by omega : a.size ≤ i+1)]
      simp
    rw [count,ite_eq_left live,show a.size-(i+1) = 0 by omega,lcp,ite_eq_right diff]

def atPos (out : Array Nat) (i : Nat) := out[i]?.getD 0

def fill (a : Buffer) (out : Array Nat) : Nat → Array Nat
  | 0 => out
  | i+1 =>
    let n := if a[i]? = a[i+1]? then atPos out (i+1)+1 else 1
    fill a (out.setIfInBounds i n) i

def table (a : Buffer) := fill a (Array.replicate a.size 0) a.size

def Exact (a : Buffer) (out : Array Nat) (lo : Nat) :=
  out.size = a.size ∧ ∀ j, lo ≤ j → atPos out j = count a j

theorem built {out : Array Nat} (h : Exact a out i) (live : i ≤ a.size) :
    Exact a (fill a out i) 0 := by
  induction i generalizing out with
  | zero => exact h
  | succ i ih =>
    obtain ⟨size,prior⟩ := h
    rw [fill]
    refine ih ⟨by simp [size],?_⟩ (by omega)
    intro j le
    by_cases same : i = j
    · subst j
      rw [prior (i+1) (Nat.le_refl _),recurrence (by omega : i < a.size),atPos]
      simp [show i < out.size by omega]
    · change atPos _ _ = _
      simp [atPos,same]
      exact prior j (by omega)

theorem table_exact (a : Buffer) : Exact a (table a) 0 := by
  apply built _ (Nat.le_refl _)
  refine ⟨by simp,?_⟩
  intro j h
  simp [atPos,count,Nat.not_lt_of_ge h]

end RCompress.LZ.RunEnds
