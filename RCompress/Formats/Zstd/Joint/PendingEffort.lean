import RCompress.Formats.Zstd.Joint.PendingMerge

namespace RCompress.Zstd.Joined.Pending.Merge
open Bands Hybrid

variable {lo i p : Nat} {xs : List Nat} {x y : Ledger}

theorem stops (sorted : xs.Pairwise (· < ·)) (above : ∀ q ∈ xs, lo ≤ q)
    (hit : p ∈ xs) (bad : compareAt x y p = false) :
    lo + visits x y xs ≤ p+1 := by
  induction xs generalizing lo with
  | nil => contradiction
  | cons a as ih =>
    have first := above a List.mem_cons_self
    rw [visits]
    split
    next ok =>
      rcases List.mem_cons.mp hit with eq|mem
      · subst p;rw [ok] at bad;contradiction
      have ⟨low,tail⟩ := List.pairwise_cons.mp sorted
      have bound := ih (lo := a+1) tail (fun b h => low b h) mem
      omega
    next =>
      have := above p hit
      omega

theorem extent (sorted : xs.Pairwise (· < ·)) (above : ∀ q ∈ xs, lo ≤ q)
    (below : ∀ q ∈ xs, q ≤ i) (fits : lo ≤ i+1) : lo + xs.length ≤ i+1 := by
  induction xs generalizing lo with
  | nil => exact fits
  | cons a as ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp below
    have ⟨low,rest⟩ := List.pairwise_cons.mp sorted
    have bound := ih (lo := a+1) rest (fun b h => low b h) tail (by omega)
    have := above a List.mem_cons_self
    rw [List.length_cons]
    omega

theorem failure (x y : Ledger) (lo n : Nat) :
    visits x y (List.range' lo n) = n ∨
    ∃ p, p < lo+n ∧ compareAt x y p = false ∧ p+1 = lo + visits x y (List.range' lo n) := by
  induction n generalizing lo with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [List.range'_succ,visits]
    split
    next =>
      rcases ih (lo+1) with eq|⟨p,low,bad,atP⟩
      · exact .inl (by omega)
      · exact .inr ⟨p,by omega,bad,by omega⟩
    next no =>
      exact .inr ⟨lo,by omega,Bool.eq_false_iff.mpr no,rfl⟩

theorem shorter (i : Nat) (x y : Ledger) :
    visits x y (scan i x.state y.state) ≤ visits x y (List.range (i+1)) := by
  rw [List.range_eq_range']
  have sorted := order i x.state y.state
  rcases failure x y 0 (i+1) with full|⟨p,before,bad,atP⟩
  · rw [full]
    apply Nat.le_trans (Hybrid.count _)
    simpa only [Nat.zero_add] using extent sorted (lo := 0) (fun _ _ => Nat.zero_le _)
      (i := i) (fun _ hit => within (mem.mp hit)) (Nat.zero_le _)
  · have bound : p ≤ i := by omega
    obtain ⟨q,here,hq,a,b⟩ := cover x.state y.state bound
    have reject : compareAt x y q = false := by
      simpa only [compareAt,decide_eq_false_iff_not,cancel (x := x) (y := y) a b] using bad
    have small := stops sorted (lo := 0) (fun _ _ => Nat.zero_le _) (mem.mpr here) reject
    omega

def choose (k i : Nat) (x y : Late) :=
  if i < min k 73 then List.range (i+1) else scan i x y

def compute (k i : Nat) (x y : Ledger) : Bool :=
  match Guard.early x y with
  | some b => b
  | none => (choose k i x.state y.state).all (compareAt x y)

theorem correct (k : Nat) : compute k i x y ↔ Cheaper i x y := by
  unfold compute
  cases h : Guard.early x y with
  | some b => exact Guard.decided h
  | none =>
    simp only [choose]
    split
    · rw [← test_iff,test,Hybrid.same h]
      simp [compareAt]
    · rw [← Bands.correct,Bands.check,Hybrid.same h]
      simp only [beq_self_eq_true,Bool.true_and,List.all_eq_true,mem]

def policy (k : Nat) : Test := ⟨compute k,fun _ _ _ => correct k⟩

def effort (k i : Nat) (x y : Ledger) :=
  if (Guard.early x y).isSome then 0
  else visits x y (choose k i x.state y.state)

def directCost (i : Nat) (x y : Ledger) :=
  if x.state.done == y.state.done then visits x y (List.range (i+1)) else 0

theorem bound (k i : Nat) (x y : Ledger) :
    effort k i x y ≤ min 73 (directCost i x y) := by
  unfold effort
  split
  · exact Nat.zero_le _
  next miss =>
    have eq : Guard.early x y = none := by
      cases h : Guard.early x y <;> simp [h] at miss ⊢
    rw [directCost,Hybrid.same eq,beq_self_eq_true,ite_eq_left rfl,choose]
    split
    next small =>
      have a := Hybrid.count (x := x) (y := y) (List.range (i+1))
      rw [List.length_range] at a
      omega
    · exact Nat.le_min.mpr ⟨Nat.le_trans (Hybrid.count _) (cap ..),shorter i x y⟩

end RCompress.Zstd.Joined.Pending.Merge
