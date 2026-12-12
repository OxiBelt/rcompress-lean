import RCompress.Spec.At

namespace RCompress.LZ

/-- Longest common prefix up to a caller-supplied bound. The indexed
    parser always passes a bound within both suffixes. -/
def lcp (a : Buffer) (i j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if a[i]? = a[j]? then lcp a (i+1) (j+1) k + 1 else 0

def compareLoop (a : Buffer) (i j offset : Nat) : Nat → Nat
  | 0 => offset
  | k+1 =>
    if a[i]? = a[j]? then compareLoop a (i+1) (j+1) (offset+1) k
    else offset

def compareAt (a : Buffer) (i j k : Nat) := compareLoop a i j 0 k

theorem loop_eq (a : Buffer) (i j offset k : Nat) :
    compareLoop a i j offset k = offset + lcp a i j k := by
  induction k generalizing i j offset with
  | zero => rfl
  | succ k ih =>
    rw [compareLoop,lcp]
    split
    · rw [ih];omega
    · rfl

theorem compare_eq (a : Buffer) (i j k : Nat) : compareAt a i j k = lcp a i j k := by
  rw [compareAt,loop_eq,Nat.zero_add]

variable {a : Buffer} {i j k n d : Nat} {p : Limits}

theorem lcp_iff : n ≤ lcp a i j k ↔ n ≤ k ∧ Agrees a i j n := by
  induction k generalizing i j n with
  | zero => cases n <;> simp [lcp,Agrees]
  | succ k ih =>
    cases n with
    | zero => simp [Agrees]
    | succ n =>
      rw [Agrees.next,lcp]
      split
      next eq => simp [eq,ih]
      next ne => simp [ne]

theorem lcp_ok (a : Buffer) (i j k : Nat) :
    lcp a i j k ≤ k ∧ Agrees a i j (lcp a i j k) := lcp_iff.mp (Nat.le_refl _)

def cap (p : Limits) (a : Buffer) (i : Nat) := min p.maxLength (a.size-i)
def minimum (p : Limits) := max 1 p.minLength

def matchLength (p : Limits) (a : Buffer) (i d : Nat) :=
  compareAt a i (i-d) (cap p a i)

theorem edge_interval : Edge p a i (.copy d n) ↔
    0 < d ∧ d ≤ i ∧ d ≤ p.window ∧ minimum p ≤ n ∧ n ≤ matchLength p a i d := by
  rw [edge_copy,matchLength,compare_eq,lcp_iff]
  simp only [cap,Range,minimum]
  constructor
  · rintro ⟨_,_,_,_,_⟩
    exact ⟨by omega,by omega,by omega,by omega,by omega,by assumption⟩
  · rintro ⟨_,_,_,_,_,_⟩
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,by assumption⟩

/-- Exact comparison count, including the first failing comparison. -/
def checked (a : Buffer) (i j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1 + if a[i]? = a[j]? then checked a (i+1) (j+1) k else 0

theorem check_count (a : Buffer) (i j k : Nat) :
    checked a i j k = min k (lcp a i j k + 1) := by
  induction k generalizing i j with
  | zero => simp [checked]
  | succ k ih =>
    rw [checked,lcp]
    split
    · rw [ih];omega
    · omega

theorem check_bound (a : Buffer) (i j k : Nat) : checked a i j k ≤ k := by
  rw [check_count];exact Nat.min_le_left ..

/-- Skip a known common prefix without changing the total. -/
theorem continue_eq (le : n ≤ k) (same : Agrees a i j n) :
    compareLoop a (i+n) (j+n) n (k-n) = compareAt a i j k := by
  rw [compare_eq,loop_eq]
  induction n generalizing i j k with
  | zero => simp
  | succ n ih =>
    obtain ⟨first,tail⟩ := Agrees.next.mp same
    obtain _|k := k
    · omega
    conv => rhs; rw [lcp,ite_eq_left first]
    rw [← ih (by omega) tail]
    rw [Nat.add_sub_add_right,show i+(n+1) = i+1+n by omega,show j+(n+1) = j+1+n by omega]
    omega

end RCompress.LZ
