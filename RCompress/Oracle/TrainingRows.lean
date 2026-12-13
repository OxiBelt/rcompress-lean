import RCompress.Prefix.LeafBound
import RCompress.Algorithms.DepthSelect

namespace RCompress.Brotli.Write.Train.Oracle
open Wire PrefixCode

/-- Enumerate exact Kraft mass, including unused main positions. -/
def layouts (n : Nat) : Nat → Nat → List (List Nat)
  | 0,budget => if budget = 0 then [[]] else []
  | k+1,budget => (List.range (min n 16)).flatMap fun d =>
    if Brotli.cost 15 d ≤ budget then
      (layouts n k (budget-Brotli.cost 15 d)).map (d::·)
    else []

def accepted (events ws : List Nat) := events.all (fun i => 0 < width ws i)

def feasibleRows (n : Nat) (events : List Nat) :=
  (layouts n n 32768).filter (accepted events)

variable {n k m : Nat} {ws events : List Nat} {b : Book}

theorem all_layouts :
    ws ∈ layouts n k m ↔ ws.length = k ∧ Run.mass 15 ws = m ∧ ∀ d ∈ ws, d < min n 16 := by
  induction k generalizing ws m with
  | zero =>
    cases ws <;> by_cases h : m = 0 <;> simp [layouts,h,Run.mass,Ne.symm]
  | succ k ih =>
    constructor
    · intro seen
      obtain ⟨d,low,hit⟩ := List.mem_flatMap.mp seen
      split at hit
      next room =>
        obtain ⟨ys,inside,rfl⟩ := List.mem_map.mp hit
        obtain ⟨len,mass,small⟩ := ih.mp inside
        exact ⟨by simp [len],show Brotli.cost 15 d + Run.mass 15 ys = m by omega,
          List.forall_mem_cons.mpr ⟨List.mem_range.mp low,small⟩⟩
      next => contradiction
    · rintro ⟨len,mass,small⟩
      cases ws with
      | nil => contradiction
      | cons d ws =>
        obtain ⟨low,rest⟩ := List.forall_mem_cons.mp small
        change Brotli.cost 15 d + Run.mass 15 ws = m at mass
        refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr low,?_⟩
        rw [ite_eq_left (show Brotli.cost 15 d ≤ m by omega)]
        exact List.mem_map.mpr ⟨ws,ih.mpr ⟨Nat.succ.inj len,by omega,rest⟩,rfl⟩

theorem exhaustive : ws ∈ feasibleRows n events ↔ Model n events ws := by
  rw [feasibleRows,List.mem_filter,all_layouts,accepted,List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨len,full,small⟩,live⟩
    have cap d (h : d ∈ ws) : d ≤ 15 := by have := small d h;omega
    rw [Run.mass_eq cap] at full
    exact ⟨len,⟨Nat.le_of_eq full,cap⟩,full,live⟩
  · rintro ⟨size,fit,full,live⟩
    refine ⟨⟨size,(Run.mass_eq fit.2).trans full,?_⟩,live⟩
    intro d h
    have := depth_limit fit full h
    have := fit.2 d h;omega

theorem represents (varied : Uniform events ≠ true) (rival : b.Sends n events) :
    ∃ ws ∈ feasibleRows n events, Match n events ws b := by
  obtain ⟨c,parsed,live⟩ := rival
  rcases (facts parsed).2 with ⟨i,rfl⟩|⟨ws,len,fit,full,shape⟩
  · exact False.elim (varied (single_uniform live))
  have complete := (Run.Aux.used_pad ws n 15).trans full
  have valid := (Run.Aux.Canonical.pad (n := n)).mpr shape
  refine ⟨_,exhaustive.mpr ⟨?_,⟨Nat.le_of_eq complete,?_⟩,complete,?_⟩,c,parsed,valid.has,live⟩
  · simp [Run.Aux.paddedTo,Nat.add_sub_of_le len]
  · intro i h
    rcases List.mem_append.mp h with yes|trailing
    · exact fit.2 _ yes
    · rw [List.eq_of_mem_replicate trailing];decide
  · intro i m
    exact (valid i).1.mp (live i m).1

end RCompress.Brotli.Write.Train.Oracle
