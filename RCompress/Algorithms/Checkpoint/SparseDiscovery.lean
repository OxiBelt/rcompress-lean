import RCompress.Algorithms.Checkpoint.ReachCeiling

namespace RCompress.LZ.Checkpoint
open Credit

def outside (s : Credit.Span) (ts : List Token) (k : Nat) :=
  if s.seed ≤ k then [] else remote s.reach ts k

def charge (s : Credit.Span) (ts : List Token) (k : Nat) :=
  if s.seed ≤ k then (0,0) else effort s.reach ts k

variable {p : Limits} {h x : Bytes} {ts : List Token} {k : Nat}

theorem outsideEq (ok : Expands p h ts x) (k : Nat) :
    outside (Credit.bill ts) ts k = (indices ts).filter (k ≤ ·) := by
  rw [outside]
  split
  · symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j mem
    obtain ⟨hit,ge⟩ := List.mem_filter.mp mem
    have := below (membership.mp hit)
    have := of_decide_eq_true ge
    omega
  · exact shiftEq (tighten ok) k

theorem noneNeeded (low : (Credit.bill ts).seed ≤ k) : visits k ts = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j mem
  have := below ((visited k j ts).mp mem)
  omega

theorem invoice (ok : Expands p h ts x) (k : Nat) :
    let s := Credit.bill ts
    (charge s ts k).1 ≤ min (effort p.window ts k).1 (s.reach-k) ∧
    (charge s ts k).2 = (visits k ts).length ∧
    (charge s ts k).2 ≤ s.reach-k := by
  intro s
  rw [charge]
  split
  next low => simp [noneNeeded low]
  next =>
    have a := tighten ok
    exact ⟨(distanceBound ok k).2.1,mass a k,(budget a k).2⟩

theorem skip (ts : List Token) (k : Nat) :
    (charge (Credit.bill ts) ts k).1 = 0 ↔ (Credit.bill ts).seed ≤ k := by
  rw [charge]
  split
  · simp_all
  next high =>
    have le := seedBound ts
    cases ts with
    | nil => exact False.elim (high <| Nat.zero_le _)
    | cons t ts =>
      have lt : ¬(Credit.bill (t::ts)).reach ≤ k := by omega
      simp [effort,lt,high]

end RCompress.LZ.Checkpoint
