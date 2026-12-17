import RCompress.Formats.Brotli.Segmentation.UnitStarts

namespace RCompress.Brotli.Segment

namespace Lane

structure Owns (marks : List Bool) (i start : Nat) : Prop where
  before : start ≤ i
  near : i < start+4
  begins : marks[start]? = some true
  closest : ∀ k, start < k → k ≤ i → marks[k]? ≠ some true

/-- At a known output position exactly three short lookbacks suffice.
    If no nearer mark is present, the fourth candidate is forced. -/
def find (f : Nat → Bool) (i : Nat) :=
  if f i then i else if f (i-1) then i-1 else if f (i-2) then i-2 else i-3

def owner (marks : List Bool) (i : Nat) :=
  find (fun k => marks[k]?.getD false) i

theorem nearest {marks : List Bool} {i j : Nat} (ok : Owns marks i j) :
    owner marks i = j := by
  obtain ⟨lo,hi,yes,last⟩ := ok
  have stop (k : Nat) (low : j < k) (high : k ≤ i) : marks[k]?.getD false = false := by
    have bad := last k low high
    cases h : marks[k]? with
    | none => rfl
    | some b => cases b <;> first | rfl | contradiction
  rw [owner,find]
  by_cases e : i = j
  · subst i;simp [yes]
  rw [stop i (by omega) (by omega)]
  by_cases a : i-1 = j
  · simp [a,yes]
  rw [stop (i-1) (by omega) (by omega)]
  by_cases b : i-2 = j
  · simp [b,yes]
  rw [stop (i-2) (by omega) (by omega)]
  simp;omega

theorem Owns.shift {marks : List Bool} {i j : Nat} (ok : Owns marks i j)
    (pre : List Bool) : Owns (pre++marks) (pre.length+i) (pre.length+j) := by
  obtain ⟨a,b,c,d⟩ := ok
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];exact c
  · intro k lo hi
    rw [List.getElem?_append_right (by omega)]
    exact d _ (by omega) (by omega)

theorem atStart {op : Rewrite} {p : Bytes} {i : Nat} (ok : isolated op p)
    (bound : i < p.length) (suffix : List Bool) : Owns (markers p ++ suffix) i 0 := by
  have width := (sizes op (p.headD 0)).2.1
  have := ok.2
  have small := (sizes op (p.headD 0)).2.2.1
  refine ⟨by omega,by omega,rfl,?_⟩
  intro k lo hi
  rw [List.getElem?_append_left (by rw [markerSize ok.1];omega)]
  cases k with
  | zero => omega
  | succ m =>
    rw [markers,List.getElem?_cons_succ,List.getElem?_replicate]
    split <;> simp

end Lane

end RCompress.Brotli.Segment
