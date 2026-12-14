import RCompress.Spec.HeaderRuns

namespace RCompress.Deflate.Screen
open RCompress.Deflate.Dynamic Describe PrefixCode

/-- Count direct one, other direct, 16, 17 and 18. -/
structure Mix where
  ones : Nat := 0
  other : Nat := 0
  same : Nat := 0
  shortZero : Nat := 0
  long : Nat := 0

def Mix.plus (s t : Mix) : Mix :=
  ⟨s.ones+t.ones,s.other+t.other,s.same+t.same,s.shortZero+t.shortZero,s.long+t.long⟩

def Mix.width (s : Mix) := s.ones+s.other+6*s.same+10*s.shortZero

def group (sym : Nat) :=
  if sym = 1 then 1 else if sym < 16 then 0 else sym

def tally (i : Nat) : Mix :=
  if i = 1 then {ones := 1}
  else if i < 16 then {other := 1}
  else if i = 16 then {same := 1}
  else if i = 17 then {shortZero := 1}
  else {long := 1}

def samples : List Run → Mix
  | [] => {}
  | r::rs => (tally r.symbol).plus (samples rs)

theorem Mix.size (s t : Mix) : (s.plus t).width = s.width+t.width := by
  simp only [Mix.width,plus];omega

variable {p : Prices} {r : Run} {prev : Option Nat} {rs : List Run} {xs : List Nat}

theorem span (h : Allowed p prev r) :
    r.count ≤ (tally r.symbol).width + 138*(tally r.symbol).long ∧
    2*r.count ≤ 5*charge p r+236*(tally r.symbol).long := by
  obtain ⟨pos,⟨cap,_⟩,x⟩ := h
  simp only [Run.count,Mix.width,tally,charge,countBits] at x ⊢
  by_cases a : r.symbol = 16
  · simp [a] at x pos ⊢;omega
  by_cases b : r.symbol = 17
  · simp [b] at x pos ⊢;omega
  by_cases c : r.symbol = 18
  · simp [c] at x pos ⊢;omega
  have small : r.symbol < 16 := by omega
  rw [ite_eq_left small]
  by_cases k : r.symbol = 1
  · simp [k] at pos ⊢;omega
  · simp only [k,small,a,b,c,↓reduceIte];omega

theorem extent (path : Plan p prev xs rs) :
    xs.length ≤ (samples rs).width+138*(samples rs).long ∧
    2*xs.length ≤ 5*cost p rs+236*(samples rs).long := by
  induction path with
  | empty => simp
  | step first _ ih =>
    have := span first
    rw [List.length_append,List.length_replicate,cost_cons,samples,Mix.size]
    simp only [Mix.plus];omega

theorem cut (path : Plan p prev xs rs) {i : Nat} (entry : 0 < width xs i) :
    ∃ l m, (samples rs).long = l+m ∧ 2*i ≤ 5*cost p rs+236*l ∧
      xs.length ≤ i+(samples rs).width+138*m := by
  induction path generalizing i with
  | empty => simp [width] at entry
  | @step v r ys rest first tail ih =>
    have len : (List.replicate r.count (r.value v)).length = r.count := List.length_replicate
    have bill := span first
    rw [width] at entry
    rw [List.length_append,len,cost_cons,samples,Mix.size]
    by_cases lt : i < r.count
    · rw [List.getElem?_append_left (by omega),List.getElem?_replicate,ite_eq_left lt,
        Option.getD_some] at entry
      have clear : (tally r.symbol).long = 0 := by
        have cap := first.2.1.1
        unfold Run.value at entry
        unfold tally
        repeat' first | contradiction | rfl | omega | split at entry | split
      refine ⟨0,(samples rest).long,?_,?_,?_⟩
      · simp [Mix.plus,clear]
      · omega
      · have := extent tail;omega
    · rw [List.getElem?_append_right (by omega),len] at entry
      obtain ⟨l,m,eq,le,right⟩ := ih (i := i-r.count) entry
      exact ⟨(tally r.symbol).long+l,m,by simp [Mix.plus,eq,Nat.add_assoc],by omega,by omega⟩

end RCompress.Deflate.Screen
