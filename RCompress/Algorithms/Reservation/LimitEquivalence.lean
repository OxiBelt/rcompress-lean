import RCompress.Algorithms.Reservation.GuardedMarks

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

def answer : Attempt → Option Result
  | .ok res => some res
  | .error _ => none

def filterResult (q : Resources) (x : Result) :=
  if Allows q (required x) then some x else none

variable {p : Budget} {q : Resources} {m : Packed} {s : Plan.State}

theorem rowExact (track : Tracks p s m) (ready : Allows q (installed m)) (k : Nat) :
    answer (tryRows p q m k) = filterResult q (Marks.run p m k) := by
  induction k generalizing s m with
  | zero =>
    rw [tryRows,Marks.run,filterResult]
    split <;> rfl
  | succ k ih =>
    rw [tryRows,Marks.run]
    cases probe : inspect p m with
    | mk a r =>
      dsimp only
      by_cases hit : a.index < m.size
      · rw [ite_eq_left hit,ite_eq_left hit]
        obtain ⟨next,eq,_⟩ := progress track probe hit
        split
        next permit =>
          exact ih next (by rwa [eq])
        next deny =>
          have bad : ¬Allows q (required (Marks.run p (update m a r) k)) := by
            intro ok
            have size := trans ok (floor next k)
            exact deny (by rwa [eq] at size)
          rw [filterResult,ite_eq_right bad]
          rfl
      · rw [ite_eq_right hit,ite_eq_right hit,filterResult]
        have last := finish track probe hit
        subst r
        split
        · rfl
        next deny => exact False.elim (deny ready)

theorem exactAttempt (p : Budget) (q : Resources) (v : Nat) :
    answer (attempt p q v) =
      if Allows q (observed (buildPacked p v)) then some (buildPacked p v) else none := by
  rw [← honest,attempt]
  split
  next yes => exact rowExact (firstTrack p) (initial.mpr yes) _
  next no =>
    have bad : ¬Allows q (required (buildPacked p v)) :=
      fun h => no (initial.mp (trans h (floor (firstTrack p) v)))
    rw [ite_eq_right bad]
    rfl

end Capped

end Marks

end RCompress.LZ.Reservation
