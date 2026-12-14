import RCompress.Algorithms.HintWalk
import RCompress.Cost.EntryStop

namespace RCompress.Container.Access

def probes (s : Region) (k : Nat) : Nat :=
  if s.count = 0 then 0
  else match _hit : quoteEntry s with
    | none => 1
    | some (cost,n) => if cost ≤ k then 1+probes (s.advance n) (k-cost) else 1
termination_by s.count
decreasing_by have := positive _hit;omega

theorem probe_bound (s : Region) (k : Nat) : probes s k ≤ (s.count+4)/5 := by
  rw [probes]
  split
  · omega
  · split
    next => omega
    next cost n hit =>
      split
      · have := probe_bound (s.advance n) (k-cost)
        have := positive hit
        omega
      · omega
termination_by s.count
decreasing_by have := positive (by assumption);omega

theorem valid_calls {s : Region} {xs : Bytes} {rs : List Row} (ok : Items rs xs)
    (input : s.bytes = xs) (k : Nat) : probes s k = visits k rs := by
  induction ok generalizing s k with
  | nil =>
    have eq : s.count = 0 := by rw [← Region.count_eq,input];rfl
    rw [probes,ite_eq_left eq];rfl
  | @cons r rs head rest one _ ih =>
    have hit : quoteEntry s = some (r.charge,head.length) := quote_ok ⟨_,_,one,rfl,input⟩
    have := positive hit
    rw [probes,ite_eq_right (by omega),hit,visits]
    simp only [ih (Region.exact input).1]

end RCompress.Container.Access
