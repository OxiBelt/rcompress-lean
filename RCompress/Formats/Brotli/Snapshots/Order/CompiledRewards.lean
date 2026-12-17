import RCompress.Formats.Brotli.Snapshots.Order.ActiveRewards
import RCompress.Formats.Brotli.Snapshots.Order.LinkTable

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

@[noinline] def apply (s : Summary) := packed.optimize s.count s.gain

def synthesize (n : Nat) (ps : Sample) : Option Cell :=
  if n ≤ 16 ∧ ps.length < 2^24 then some (apply (summarize n ps)) else none

variable {n : Nat} {ps : Sample}

theorem refined (limit : n ≤ 16) (size : ps.length < 2^24) :
    apply (summarize n ps) = solution n (reward n ps) := by
  rw [apply]
  change packed.optimize n (summarize n ps).gain = _
  rw [decodeEq limit (small size),compiled]

theorem refused (n : Nat) (ps : Sample) :
    synthesize n ps = none ↔ 16 < n ∨ 2^24 ≤ ps.length := by
  rw [synthesize]
  split <;> simp <;> omega

theorem exact {c : Cell} (ok : Admitted n ps) (got : synthesize n ps = some c) :
    let order := c.rev.reverse
    order.Perm (List.range n) ∧ c.total + sumWidth ps order = ps.length*bits n ∧
      ∀ other, other.Perm (List.range n) → sumWidth ps order ≤ sumWidth ps other := by
  rw [synthesize] at got
  split at got
  next h =>
    rw [refined h.1 h.2] at got
    cases got
    obtain ⟨perm,win⟩ := Pages.solved ok
    have e := (OrderDP.optimum n (reward n ps)).2.1
    exact ⟨perm,by rw [e];exact account perm ok,win⟩
  next => contradiction

theorem correct (ok : Admitted n ps) (limit : n ≤ 16) (size : ps.length < 2^24) :
    ∃ c, synthesize n ps = some c ∧
      (∀ other, other.Perm (List.range n) → sumWidth ps c.rev.reverse ≤ sumWidth ps other) := by
  have h : synthesize n ps = some (apply (summarize n ps)) := by
    rw [synthesize,ite_eq_left ⟨limit,size⟩]
  exact ⟨_,h,(exact ok h).2.2⟩

end Pages

end RCompress.Brotli.Snapshots.OrderDP
