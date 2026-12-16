import RCompress.Formats.Zstd.Joint.HeaderDistinction

namespace RCompress.Zstd.Joined.Stored

/-- A fixed charge and finitely many nonnegative increases, in bits. -/
structure Meter where
  base : Nat
  rises : List (Nat × Nat)
  deriving Repr, Inhabited

namespace Meter

def sum (n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (t,k)::as => (if t ≤ n then k else 0) + sum n as

def pay (c : Meter) (n : Nat) := c.base + sum n c.rises

variable {n x y p h : Nat} (c : Meter)

theorem ordered (le : x ≤ y) : c.pay x ≤ c.pay y := by
  apply Nat.add_le_add_left
  generalize c.rises = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    cases r
    rw [sum,sum]
    split <;> split <;> omega

theorem flat (notHit : n+1 ∉ c.rises.map Prod.fst) : c.pay (n+1) = c.pay n := by
  apply congrArg (c.base + ·)
  generalize c.rises = xs at *
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨t,k⟩ := r
    simp only [List.map_cons,List.mem_cons,not_or] at notHit
    rw [sum,sum,ih notHit.2]
    split <;> split <;> omega

/-- Retain only positive shifts within the remaining count horizon. -/
def trials (n h : Nat) : List Nat :=
  0 :: ((c.rises.map fun z => z.1 - n).filter fun p => decide (0 < p ∧ p ≤ h))

theorem count (n h : Nat) : (c.trials n h).length ≤ c.rises.length + 1 := by
  rw [trials,List.length_cons]
  exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_map];exact Nat.le_refl _))

theorem inside (hit : p ∈ c.trials n h) : p ≤ h := by
  rcases List.mem_cons.mp hit with rfl|elem
  · exact Nat.zero_le _
  · exact (of_decide_eq_true (List.mem_filter.mp elem).2).2

theorem reaches (small : p ≤ h) :
    ∃ q ∈ c.trials n h, q ≤ p ∧ c.pay (n+q) = c.pay (n+p) := by
  induction p with
  | zero => exact ⟨0,List.mem_cons_self,Nat.le_refl _,rfl⟩
  | succ p ih =>
    by_cases yes : n+p+1 ∈ c.rises.map Prod.fst
    · obtain ⟨r,mem,eq⟩ := List.mem_map.mp yes
      refine ⟨p+1,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,
        decide_eq_true ⟨Nat.succ_pos _,small⟩⟩),Nat.le_refl _,rfl⟩
      exact List.mem_map.mpr ⟨r,mem,by simp only [eq];omega⟩
    obtain ⟨q,hit,bound,same⟩ := ih (by omega)
    exact ⟨q,hit,by omega,same.trans (c.flat yes).symm⟩

theorem cheaper (x a y b h : Nat) :
    (∀ p ≤ h, a + c.pay (x+p) ≤ b + c.pay (y+p)) ↔
    ∀ p ∈ c.trials x h, a + c.pay (x+p) ≤ b + c.pay (y+p) := by
  refine ⟨fun all _ hit => all _ (inside c hit),?_⟩
  intro check p small
  obtain ⟨q,hit,le,eq⟩ := c.reaches (n := x) small
  have low := check q hit
  have := c.ordered (Nat.add_le_add_left le y)
  omega

end Meter

def litMeter (u : Bool) : Meter := ⟨8,[(1,if u then 8 else 0),(32,8),(4096,8)]⟩

def seqMeter : Meter := ⟨8,[(1,33),(128,8),(32512,8)]⟩

theorem lit_value (u : Bool) (n : Nat) : (litMeter u).pay n = 8 * header u n := by
  by_cases empty : n = 0
  · cases u <;> simp [Meter.pay,litMeter,Meter.sum,header,Quotient.literalHeader,empty]
  have start : 1 ≤ n := by omega
  simp only [Meter.pay,litMeter,Meter.sum,header,Quotient.literalHeader,ite_eq_left start,
    Nat.min_eq_left start]
  by_cases low : n < 32
  · have below : ¬4096 ≤ n := by omega
    cases u <;> simp [low,Nat.not_le.mpr low,below]
  by_cases high : n < 4096
  · cases u <;> simp [low,Nat.le_of_not_gt low,high,Nat.not_le.mpr high]
  · cases u <;> simp [low,Nat.le_of_not_gt low,high,Nat.le_of_not_gt high]

theorem seq_value (n : Nat) : seqMeter.pay n = overhead n := by
  by_cases empty : n = 0
  · simp [Meter.pay,seqMeter,Meter.sum,overhead,empty]
  have start : 1 ≤ n := by omega
  simp only [Meter.pay,seqMeter,Meter.sum,overhead,Quotient.amount,
    ite_eq_left start,ite_eq_right empty]
  by_cases low : n < 128
  · have below : ¬32512 ≤ n := by omega
    simp [low,Nat.not_le.mpr low,below]
  by_cases high : n < 32512
  · simp [low,Nat.le_of_not_gt low,high,Nat.not_le.mpr high]
  · simp [low,Nat.le_of_not_gt low,high,Nat.le_of_not_gt high]

theorem four (u : Bool) (x y h : Nat) :
    ((litMeter u).trials x h).length ≤ 4 ∧ (seqMeter.trials y h).length ≤ 4 :=
  ⟨Meter.count ..,Meter.count ..⟩

end RCompress.Zstd.Joined.Stored
