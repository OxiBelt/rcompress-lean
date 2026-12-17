import RCompress.Algorithms.Reservation.MarkedState
import RCompress.Algorithms.Reservation.GrowTable

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

structure Miss where
  stop : Failure
  reads : Nat
  words : Nat
  deriving Repr

def run (p : Budget) (m : Packed) : Nat → Except Miss Packed
  | 0 => .ok m
  | k+1 =>
    let (a,r) := inspect p m
    if a.index < m.size then run p (update m a r) k
    else .error ⟨⟨m.size,a.probes⟩,r,m.bits.size⟩

def buildPacked (p : Budget) (v : Nat) := run p seedState v

def Same (p : Budget) : Except Failure Plan.State → Except Miss Packed → Prop
  | .ok s, .ok m => Tracks p s m
  | .error e, .error f => e = f.stop ∧ f.words = f.reads/64+1 ∧
      ∃ xs, Best p (e.atSize-1) xs ∧ f.reads = xs.sum
  | _,_ => False

variable {p : Budget} {s : Plan.State} {m : Packed}

theorem runEq (track : Tracks p s m) (k : Nat) :
    Same p (fill p s k) (run p m k) := by
  induction k generalizing s m with
  | zero => exact track
  | succ k ih =>
    rw [fill,step,run,inspectEq track,track.size]
    dsimp only
    by_cases yes : (scan p s).index < s.rows.size
    · rw [ite_eq_left yes,ite_eq_left yes]
      exact ih (nextTrack track yes)
    · rw [ite_eq_right yes,ite_eq_right yes]
      have endAt : spentThrough s.rows (scan p s).index = m.high := by
        rw [track.high,spentThrough,Nat.min_eq_left (by omega),last]
      rw [endAt]
      have pos := track.ok.inside
      obtain ⟨xs,best,eq⟩ := track.ok.valid (s.rows.size-1) (by omega)
      refine ⟨rfl,track.storage,xs,best,?_⟩
      dsimp only
      rw [track.high,last,fee,eq]
      rfl

theorem buildEq (p : Budget) (v : Nat) :
    Same p (Plan.build p v) (buildPacked p v) := runEq (firstTrack p) v

end Marks

end RCompress.LZ.Reservation
