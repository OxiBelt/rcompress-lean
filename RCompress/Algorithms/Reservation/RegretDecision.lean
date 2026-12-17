import RCompress.Algorithms.Reservation.RegretReduction

namespace RCompress.LZ.Reservation

namespace Regret

def query (p : Budget) (c : Curve) (v g : Nat) : Bool × Nat :=
  match Plan.build (impose p c g) v with
  | .ok s => (true,s.probes)
  | .error e => (false,e.probes)

def possible (p : Budget) (c : Curve) (v g : Nat) := (query p c v g).1

def Rising (f : Nat → Bool) := ∀ {i j}, i ≤ j → f i → f j

variable {p : Budget} {c : Curve} {v g : Nat}

theorem probeBound (p : Budget) (c : Curve) (v g : Nat) :
    (query p c v g).2 ≤ 2*v-1 := by
  rw [query]
  cases hit : Plan.build (impose p c g) v with
  | error _ => exact (Plan.failedCount hit).2
  | ok _ => exact (Plan.probeCount hit).2

theorem possibleIff :
    possible p c v g ↔ ∃ xs, Valid (impose p c g) v xs := by
  rw [possible,query,← Plan.existsBuild]
  cases Plan.build (impose p c g) v <;> simp

theorem decision (ref : Faithful p v c) :
    possible p c v g ↔ ∃ xs, Valid p v xs ∧ Within p v xs g := by
  rw [possibleIff]
  exact exists_congr fun _ => reduction ref

theorem rising (p : Budget) (c : Curve) (v : Nat) : Rising (possible p c v) := by
  intro i j le hit
  obtain ⟨xs,ok⟩ := possibleIff.mp hit
  exact possibleIff.mpr ⟨xs,relax ok le⟩

end Regret

end RCompress.LZ.Reservation
