import RCompress.Cost.RepeatLaneCost

namespace RCompress.Deflate.Describe.Number

def startCount (seed : Bool) (n t : Nat) :=
  if seed = true ∨ n = 0 ∨ 0 < t then 0 else 1

def noShort (seed : Bool) (n t : Nat) : Lane :=
  ⟨⟨startCount seed n t,0,0,t⟩,false⟩

def short (t r : Nat) : Lane := ⟨⟨0,r,1,t⟩,true⟩
def priorLane (t s : Nat) : Lane := ⟨⟨0,0,s,t⟩,false⟩

def lanes (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :=
  noShort seed n t ::
    if w = 0 ∧ 0 < p 17 then
      if shortWins p w then (List.range 5).map (short t)
      else (List.range' 1 3).map (priorLane t)
    else []

variable {p : Prices} {w n t : Nat} {seed : Bool} {c : Counts} {l : Lane}

theorem lane_start (mem : l ∈ lanes p w seed n t) : Start l w seed n ∧ l.base.t = t := by
  rcases List.mem_cons.mp mem with rfl|rest
  · simp only [Start,noShort,startCount];split <;> grind
  · split at rest
    next zero =>
      split at rest
      · obtain ⟨r,_,rfl⟩ := List.mem_map.mp rest
        simp [short,Start,zero.1];omega
      · obtain ⟨s,range,rfl⟩ := List.mem_map.mp rest
        have := List.mem_range'.mp range
        simp [priorLane,Start];omega
    next => contradiction

theorem representation (ok : Legal p w seed n c) (small : Reduced p w seed c) :
    ∃ l ∈ lanes p w seed n c.t, ∃ z, l.join z = c := by
  by_cases disabled : c.s = 0
  · refine ⟨_,List.mem_cons_self,⟨c.d-startCount seed n c.t,c.r⟩,?_⟩
    have enough : startCount seed n c.t ≤ c.d := by
      unfold startCount
      unfold Legal Counts.most at ok
      split <;> grind
    rw [Lane.join,noShort]
    simp only [Nat.add_sub_of_le enough,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
    cases c;simp_all
  have enabled : w = 0 ∧ 0 < p 17 := by unfold Legal at ok;omega
  rw [lanes,ite_eq_left enabled]
  unfold Reduced at small
  split
  next yes =>
    rw [ite_eq_left yes] at small
    refine ⟨short c.t c.r,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_range.mpr small,rfl⟩),⟨c.d,c.s-1⟩,?_⟩
    simp [Lane.join,short,Nat.add_sub_of_le (by omega : 1 ≤ c.s)]
  next no =>
    rw [ite_eq_right no] at small
    have range : c.s ∈ List.range' 1 3 := by
      unfold floor17 at small
      rw [List.mem_range'_1];split at small <;> omega
    refine ⟨priorLane c.t c.s,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,range,rfl⟩),⟨c.d,c.r⟩,?_⟩
    simp [Lane.join,priorLane]

theorem few (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :
    (lanes p w seed n t).length ≤ 6 := by
  unfold lanes
  split
  · split <;> simp
  · simp

end RCompress.Deflate.Describe.Number
