import RCompress.Algorithms.Reservation.LimitEquivalence

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

variable {p : Budget} {q : Resources} {s : Plan.State} {m : Packed}
    {v k : Nat} {e : Refusal}

theorem bounds (track : Tracks p s m) :
    m.reads ≤ m.high ∧ m.probes ≤ 2*(m.size-1) ∧ 0 < m.size := by
  have hi := track.ok.inside
  have eq := track.ok.accounting
  rw [track.size,track.probes,track.reads,track.high,last]
  exact ⟨(orderIff track.ok.valid hi (by omega)).mpr (by omega),by omega,by omega⟩

def Limited (q : Resources) (v : Nat) (e : Refusal) :=
  Allows q e.used ∧ ¬Allows q e.missing ∧ e.rows ≤ v+1 ∧ e.probes ≤ 2*v

theorem refusal (track : Tracks p s m) (ready : Allows q (installed m))
    (limit : m.size+k = v+1) (out : tryRows p q m k = .error e) :
    Limited q v e := by
  induction k generalizing s m with
  | zero =>
    rw [tryRows] at out
    split at out
    next => contradiction
    next bad =>
      cases out
      have ⟨charge,probes,_⟩ := bounds track
      exact ⟨⟨ready.1,Nat.le_trans charge ready.2⟩,bad,by dsimp only;omega,
        by dsimp only;omega⟩
  | succ k ih =>
    rw [tryRows] at out
    cases probe : inspect p m with
    | mk a r =>
      rw [probe] at out
      dsimp only at out
      split at out
      next hit =>
        split at out
        next yes =>
          obtain ⟨next,eq,_⟩ := progress track probe hit
          exact ih next (by rwa [eq]) (by dsimp only [update];omega) out
        next bad =>
          cases out
          have ⟨_,_,charge,probes⟩ := events track probe
          exact ⟨⟨ready.1,Nat.le_trans charge ready.2⟩,bad,by dsimp only;omega,
            by dsimp only;omega⟩
      next => contradiction

theorem safeRefusal (out : attempt p q v = .error e) : Limited q v e := by
  rw [attempt] at out
  split at out
  next yes => exact refusal (firstTrack p) (initial.mpr yes) (by change 1+v = _;omega) out
  next no =>
    cases out
    exact ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,fun h => no h.1,Nat.zero_le _,Nat.zero_le _⟩

end Capped

end Marks

end RCompress.LZ.Reservation
