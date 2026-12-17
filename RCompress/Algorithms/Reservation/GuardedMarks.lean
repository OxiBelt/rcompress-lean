import RCompress.Algorithms.Reservation.FrontierBound

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

/-- A resource refusal is distinct from an exhaustive negative answer.
    Record work already spent and the first unmet requirement. -/
structure Refusal where
  rows : Nat
  probes : Nat
  used : Resources
  missing : Resources
  deriving Repr

abbrev Attempt := Except Refusal Result

def tryRows (p : Budget) (q : Resources) (m : Packed) : Nat → Attempt
  | 0 =>
    if Allows q (required (.ok m)) then .ok (.ok m)
    else .error ⟨m.size,m.probes,⟨m.bits.size,m.reads⟩,required (.ok m)⟩
  | k+1 =>
    let (a,r) := inspect p m
    if a.index < m.size then
      if Allows q (nextUse m a) then tryRows p q (update m a r) k
      else .error ⟨m.size,a.probes,⟨m.bits.size,r⟩,nextUse m a⟩
    else .ok (.error (stop m a r))

def attempt (p : Budget) (q : Resources) (v : Nat) : Attempt :=
  if 0 < q.words then tryRows p q seedState v
  else .error ⟨0,0,⟨0,0⟩,⟨1,0⟩⟩

variable {p : Budget} {m : Packed} {s : Plan.State}

theorem floor (track : Tracks p s m) (k : Nat) :
    Allows (required (Marks.run p m k)) (installed m) := by
  induction k generalizing s m with
  | zero =>
    simp only [Marks.run,required,installed,Allows]
    omega
  | succ k ih =>
    rw [Marks.run]
    cases probe : inspect p m with
    | mk a r =>
      dsimp only
      split
      next hit =>
        obtain ⟨next,eq,larger⟩ := progress track probe hit
        have bound := ih next
        rw [eq] at bound
        exact trans bound larger
      next done =>
        have endAt := finish track probe done
        simp only [required,installed,Allows]
        omega

end Capped

end Marks

end RCompress.LZ.Reservation
