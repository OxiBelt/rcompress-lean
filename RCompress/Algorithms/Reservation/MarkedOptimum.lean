import RCompress.Algorithms.Reservation.MarkedHistory
import RCompress.Algorithms.Reservation.MarkedBuild
import RCompress.Algorithms.Reservation.ExactPlanner

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

def solvePacked (p : Budget) (v : Nat) : Option (List Nat) :=
  match buildPacked p v with
  | .error _ => none
  | .ok m => some (replay m).1.reverse

variable {p : Budget} {v : Nat} {m : Packed} {e : Miss}

theorem reference (hit : buildPacked p v = .ok m) :
    ∃ s, Plan.build p v = .ok s ∧ Tracks p s m ∧ s.rows.size = v+1 := by
  have same := buildEq p v
  rw [hit] at same
  cases eq : Plan.build p v with
  | error f => rw [eq] at same;exact False.elim same
  | ok s =>
    rw [eq] at same
    exact ⟨_,rfl,same,(success eq).2⟩

theorem obstruction (miss : buildPacked p v = .error e) :
    Plan.build p v = .error e.stop ∧ e.words = e.reads/64+1 ∧
    ∃ xs, Best p (e.stop.atSize-1) xs ∧ e.reads = xs.sum := by
  have same := buildEq p v
  rw [miss] at same
  cases eq : Plan.build p v with
  | ok s => rw [eq] at same;exact False.elim same
  | error f =>
    rw [eq,Same] at same
    obtain ⟨rfl,rest⟩ := same
    exact ⟨rfl,rest⟩

theorem exactPacked (p : Budget) (v : Nat) : solvePacked p v = oracle p v := by
  rw [solvePacked]
  cases out : buildPacked p v with
  | error f =>
    have ⟨bad,le⟩ := failure (obstruction out).1
    exact (noneIff.mpr (bad.2.2.1 v le)).symm
  | ok t =>
    obtain ⟨s,_,track,size⟩ := reference out
    obtain ⟨xs,best,_⟩ := track.ok.valid v (by omega)
    simp only [replayEq track size best,List.reverse_reverse,correct.mpr best]

theorem equal (p : Budget) (v : Nat) : solvePacked p v = Plan.solve p v := by
  rw [exactPacked,Plan.exactSolution]

end Marks

end RCompress.LZ.Reservation
