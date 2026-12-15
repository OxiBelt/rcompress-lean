import RCompress.Spec.RunCensus

namespace RCompress.Deflate.Describe.Number
open RCompress.Deflate.Dynamic

def increment (s : Nat) (c : Counts) :=
  if s = 16 then { c with r := c.r+1 }
  else if s = 17 then { c with s := c.s+1 }
  else if s = 18 then { c with t := c.t+1 }
  else { c with d := c.d+1 }

def tally (rs : List Run) := rs.foldr (fun r => increment r.symbol) ⟨0,0,0,0⟩

variable {p : Prices} {w n : Nat} {seed : Bool} {r : Run} {rs : List Run} {c : Counts}

theorem classify (ok : Allowed p (prior w seed) r) (same : r.value (prior w seed) = w) :
    (r.symbol = w ∧ r.symbol < 16 ∧ r.count = 1 ∧ countBits r.symbol = 0) ∨
    (r.symbol = 16 ∧ seed = true ∧ 3 ≤ r.count ∧ r.count ≤ 6) ∨
    (r.symbol = 17 ∧ w = 0 ∧ 3 ≤ r.count ∧ r.count ≤ 10) ∨
    (r.symbol = 18 ∧ w = 0 ∧ 11 ≤ r.count ∧ r.count ≤ 138) := by
  obtain ⟨_,⟨le,before⟩,bound⟩ := ok
  by_cases raw : r.symbol < 16
  · left
    rw [Run.value,ite_eq_left raw] at same
    refine ⟨same,raw,by rw [Run.count,ite_eq_left raw],?_⟩
    unfold countBits;repeat' first | split | omega
  · obtain h|h|h : r.symbol = 16 ∨ r.symbol = 17 ∨ r.symbol = 18 := by omega
    · have yes : seed = true := by
        cases seed <;> simp [prior,h] at *
      simp [countBits,h] at bound
      simp [h,yes,Run.count];omega
    · simp [countBits,h] at bound
      have zero : w = 0 := by simpa [Run.value,h] using same.symm
      simp [h,zero,Run.count];omega
    · simp [countBits,h] at bound
      have zero : w = 0 := by simpa [Run.value,h] using same.symm
      simp [h,zero,Run.count];omega

theorem plus (ok : Allowed p (prior w seed) r) (same : r.value (prior w seed) = w)
    (tail : Legal p w true n c) :
    Legal p w seed (r.count+n) (increment r.symbol c) ∧
      bill p w (increment r.symbol c) = charge p r + bill p w c := by
  have pos := ok.1
  rcases classify ok same with ⟨eq,small,unit,no⟩|⟨eq,yes,lo,hi⟩|
    ⟨eq,zero,lo,hi⟩|⟨eq,zero,lo,hi⟩
  · have d : increment r.symbol c = {c with d := c.d+1} := by
      unfold increment;repeat' first | rfl | split | omega
    rw [d]
    rw [eq] at pos no
    constructor
    · simp only [Legal,Counts.least,Counts.most] at tail ⊢;grind
    · simp only [bill,charge,no,eq,Nat.succ_mul];omega
  all_goals
    constructor
    · simp [Legal,Counts.least,Counts.most,eq,increment] at tail ⊢
      grind
    · simp [bill,charge,eq,increment,Nat.add_mul,countBits]
      omega

theorem capture (path : Plan p (prior w seed) (List.replicate n w) rs) :
    Legal p w seed n (tally rs) ∧ bill p w (tally rs) = cost p rs := by
  induction n using Nat.strongRecOn generalizing rs seed with
  | ind n ih =>
    cases n with
    | zero =>
      rw [path.nil]
      exact ⟨zero ..,by simp [tally,bill,cost]⟩
    | succ n =>
      obtain ⟨r,tail,rfl,mem,plan⟩ := take_first path
      obtain ⟨ok,same,le⟩ := available_iff.mp mem
      have pos := r.positive
      obtain ⟨live,amount⟩ := ih (n+1-r.count) (by omega) (seed := true) plan
      obtain ⟨valid,price⟩ := plus ok same live
      rw [Nat.add_sub_of_le le] at valid
      rw [amount] at price
      exact ⟨valid,price⟩

end RCompress.Deflate.Describe.Number
