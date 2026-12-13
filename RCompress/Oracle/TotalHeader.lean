import RCompress.Oracle.TrainingRows

namespace RCompress.Brotli.Write.Train.Oracle
open PrefixCode

def exact (n : Nat) (events : List Nat) :=
  if Uniform events then some (Entry.mk (.singleton n (events.headD 0)) 0)
  else solve (histogram n events) (feasibleRows n events)

def Global (n : Nat) (events : List Nat) (x : Entry) :=
  Rated n events x ∧ ∀ b, b.Sends n events → x.total ≤ price b events

variable {n k : Nat} {events : List Nat}

theorem enough (small : n ≤ 256) : floor n = 4+alphabetBits n := by
  unfold floor alphabetBits
  split
  · decide
  next large =>
    have log := (Nat.log2_lt (by omega : n-1 ≠ 0)).mpr (show n-1 < 2^8 by omega)
    omega

/-- The optimum includes every auxiliary spelling, all regular main
    arrays with support supersets, and singleton main codes. The
    mathematical statement has no practical enumeration guarantee. -/
theorem global (small : n ≤ 256) (src : Source n events) :
    ∃ x, exact n events = some x ∧ Global n events x := by
  rw [exact]
  split
  next same =>
    obtain ⟨ok,zero⟩ := mono src same
    refine ⟨_,rfl,⟨ok,zero.symm⟩,?_⟩
    rintro b ⟨c,read,_⟩
    have lower : floor n ≤ b.bits.length := (facts read).1
    rw [enough small] at lower
    change (Uniform.leaf n (events.headD 0)).length + 0 ≤ _
    rw [Uniform.leaf_length,price];omega
  next many =>
    have legal := fun ws (hit : ws ∈ feasibleRows n events) => exhaustive.mp hit
    have start := supported src many (trained_mem (by omega : n ≤ 32768) events)
    have seen := exhaustive.mpr start
    obtain ⟨x,hit,rated,best⟩ := complete src legal (List.ne_nil_of_mem seen)
    refine ⟨x,hit,rated,?_⟩
    intro other valid
    obtain ⟨row,m,matchRow⟩ := represents many valid
    exact best row m other matchRow

theorem size_bound (n k budget : Nat) : (layouts n k budget).length ≤ min n 16 ^ k := by
  induction k generalizing budget with
  | zero => rw [layouts];split <;> simp
  | succ k ih =>
    rw [layouts,List.length_flatMap,Nat.pow_succ,Nat.mul_comm]
    let step (d : Nat) :=
      if Brotli.cost 15 d ≤ budget then
        (layouts n k (budget-Brotli.cost 15 d)).map (d::·)
      else []
    have pieces (ds : List Nat) :
        (ds.map (fun d => (step d).length)).sum ≤ ds.length*(min n 16)^k := by
      induction ds with
      | nil => simp
      | cons d ds tail =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        have bound : (step d).length ≤ (min n 16)^k := by
          unfold step
          split
          · rw [List.length_map];exact ih _
          · exact Nat.zero_le _
        omega
    simpa only [List.length_range] using pieces (List.range (min n 16))

theorem trials (n : Nat) (events : List Nat) :
    (feasibleRows n events).length ≤ (min n 16)^n :=
  Nat.le_trans (List.length_filter_le ..) (size_bound n n _)

end RCompress.Brotli.Write.Train.Oracle
