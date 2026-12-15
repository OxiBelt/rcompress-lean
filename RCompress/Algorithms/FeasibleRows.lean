import RCompress.Cost.QuoteArithmetic

namespace RCompress.Deflate.Describe.Number.Cut

def take (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :=
  (lanes p w seed n t).take ((n-11*t)/3+1)

variable {p : Prices} {w n t i : Nat} {seed : Bool} {l : Lane}

theorem least (hit : (lanes p w seed n t)[i]? = some l) :
    11*t + 3*i ≤ l.base.least := by
  rw [lanes] at hit
  cases i with
  | zero =>
    cases hit
    simp [Counts.least,noShort]
  | succ i =>
    rw [List.getElem?_cons_succ] at hit
    split at hit
    next =>
      split at hit
      · rw [List.getElem?_map] at hit
        obtain ⟨r,atI,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atI
        rw [List.getElem_range] at eq
        simp only [short,Counts.least];omega
      · rw [List.getElem?_map] at hit
        obtain ⟨s,atI,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atI
        rw [List.getElem_range'] at eq
        simp only [priorLane,Counts.least];omega
    next => contradiction

theorem start (p : Prices) (w n : Nat) (l : Lane) :
    l.base.least ≤ (l.solve p w n).least := by
  simp only [Lane.solve,Lane.join,Counts.least];omega

theorem missing (mem : l ∈ (lanes p w seed n t).drop ((n-11*t)/3+1)) :
    ¬Legal p w seed n (l.solve p w n) := by
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_drop] at hit
  have low := least hit
  have step := start p w n l
  intro yes
  have := yes.1
  omega

end RCompress.Deflate.Describe.Number.Cut
