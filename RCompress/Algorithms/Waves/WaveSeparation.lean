import RCompress.Algorithms.Waves.PointerDoubling

namespace RCompress.LZ.Wave

/-- One-based dependency. The sentinel 0 is absorbing. An out-of-range
    index remains fixed, matching the masked lookup of the issue table. -/
def parent (xs : List Op) : Nat → Nat
  | 0 => 0
  | i+1 =>
    match xs[i]? with
    | none => i+1
    | some (.byte _) => 0
    | some (.back d) => i+1-d

def ancestor (xs : List Op) : Nat → Nat → Nat
  | 0,i => i
  | n+1,i => parent xs (ancestor xs n i)

theorem step_address (xs : List Op) (z : Cell) :
    (route (compile xs).toArray z).address = parent xs z.address := by
  cases z with
  | literal | history => rfl
  | lane i =>
    rw [route,List.getElem?_toArray,lookup,Cell.address,parent]
    cases xs[i]? with
    | none => rfl
    | some x =>
      cases x with
      | byte => rfl
      | back d =>
        simp only [Option.map_some,Option.getD_some,seed]
        split <;> simp only [Cell.address] <;> omega

theorem walked (xs : List Op) (n : Nat) (z : Cell) :
    (walk (compile xs) n z).address = ancestor xs n z.address := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,step_address,ih,ancestor]

theorem parent_le (xs : List Op) (i : Nat) : parent xs i ≤ i := by
  cases i with
  | zero => exact Nat.le_refl _
  | succ i =>
    rw [parent]
    rcases xs[i]? with _|(_|_) <;> simp

theorem within (xs : List Op) (n i : Nat) : ancestor xs n i ≤ i := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [ancestor];exact Nat.le_trans (parent_le ..) ih

theorem zero (xs : List Op) (n : Nat) : ancestor xs n 0 = 0 := Nat.eq_zero_of_le_zero (within ..)

theorem add (xs : List Op) (n m i : Nat) :
    ancestor xs (n+m) i = ancestor xs m (ancestor xs n i) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,ancestor,ih,ancestor]

theorem more (xs : List Op) {n m : Nat} (le : n ≤ m) (i : Nat) :
    ancestor xs m i ≤ ancestor xs n i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add]
  exact within ..

def Resolved (xs : List Op) (steps : Nat) :=
  ∀ t, t ≤ xs.length → ancestor xs steps t = 0

theorem exact_iff (xs : List Op) (r : Nat) :
    (power (compile xs) r).all ready ↔ Resolved xs (2^r) := by
  rw [List.all_eq_true]
  have eq (i : Nat) (c : Cell) (hit : (power (compile xs) r)[i]? = some c) :
      c.address = ancestor xs (2^r) (i+1) := by
    rw [← located hit,logarithmic,walked,Cell.address]
  constructor
  · intro all t ok
    cases t with
    | zero => exact zero xs _
    | succ i =>
      have bound : i < (power (compile xs) r).length := by rw [power_length,count];omega
      have hit := List.getElem?_eq_getElem bound
      rw [← eq _ _ hit]
      exact (terminal _).mp (all _ (List.mem_of_getElem? hit))
  · intro solved c mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    rw [power_length,count] at lt
    rw [terminal,eq _ _ hit]
    exact solved _ lt

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {h out : Bytes} {xs : List Op} {i n d : Nat}

theorem finished (ok : execute h xs = some out) (r : Nat) :
    materialize h xs r = some out ↔ Resolved xs (2^r) := by
  rw [materialized ok,← exact_iff]
  split <;> simp_all

theorem descending (d : Nat) (le : i ≤ n) :
    parent (List.replicate n (.back d)) i = i-d := by
  cases i with
  | zero => simp [parent]
  | succ i =>
    rw [parent,List.getElem?_replicate,ite_eq_left (show i < n from le)]

theorem steps (d k : Nat) (le : i ≤ n) :
    ancestor (List.replicate n (.back d)) k i = i-k*d := by
  induction k with
  | zero => simp [ancestor]
  | succ k ih =>
    rw [ancestor,ih,descending d (by omega),Nat.succ_mul,Nat.sub_add_eq]

theorem uniform (n d k : Nat) :
    Resolved (List.replicate n (.back d)) k ↔ n ≤ k*d := by
  simp only [Resolved,List.length_replicate]
  constructor
  · intro all
    have last := all n (Nat.le_refl _)
    rw [steps _ _ (Nat.le_refl _)] at last
    omega
  · intro bound j hj
    rw [steps _ _ hj]
    omega

def roundsFor (n d : Nat) :=
  if n ≤ d then 0 else ((n-1)/d).log2 + 1

theorem stages (pos : 0 < d) (n r : Nat) : roundsFor n d ≤ r ↔ n ≤ 2^r*d := by
  rw [roundsFor]
  split
  next short =>
    have h := Nat.mul_le_mul_right d (show 1 ≤ 2^r from Nat.pow_pos (by decide))
    omega
  next many =>
    have nonzero : (n-1)/d ≠ 0 := by
      have h : ¬(n-1)/d < 1 := by rw [Nat.div_lt_iff_lt_mul pos];omega
      omega
    rw [← Nat.lt_iff_add_one_le,Nat.log2_lt nonzero,Nat.div_lt_iff_lt_mul pos]
    omega

theorem constant (valid : 0 < d) (fit : d ≤ h.length) (n r : Nat) :
    materialize h (List.replicate n (.back d)) r = some (scalar h d n) ↔ roundsFor n d ≤ r := by
  rw [finished (copied n valid fit),uniform,stages valid]

theorem worst (w r : Nat) :
    (∀ (a b : Bytes) (ops : List Op), ops.length ≤ w → execute a ops = some b →
      materialize a ops r = some b) ↔ w ≤ 2^r := by
  constructor
  · intro works
    have pos : 0 < 1 := by decide
    have fit : 1 ≤ ([0] : Bytes).length := by decide
    have hit := works _ _ _ (Nat.le_of_eq List.length_replicate) (copied w pos fit)
    rw [constant pos fit,stages pos,Nat.mul_one] at hit
    exact hit
  · exact fun bound _ _ _ le run => full run (Nat.le_trans le bound)

end RCompress.LZ.Wave
