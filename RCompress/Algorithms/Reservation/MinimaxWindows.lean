import RCompress.Algorithms.Reservation.MinimaxAgreement
import RCompress.Algorithms.Reservation.DemandRegret

namespace RCompress.LZ.Reservation

namespace Regret

def bill (p : Budget) (v : Nat) : Option (List Nat) × Nat :=
  match start : Plan.build p v with
  | .error f => (none,f.probes)
  | .ok s =>
    let c := profile start
    let r := locate p c v
    let pre := s.probes+r.probes
    match Plan.build (impose p c r.gap) v with
    | .error f => (none,pre+f.probes)
    | .ok t => (some (Plan.events t.rows v).reverse,pre+t.probes)

theorem fullBound (p : Budget) (v : Nat) :
    (bill p v).1 = solve p v ∧ (bill p v).2 ≤ (height v+2)*(2*v-1) := by
  have identity : (height v+2)*(2*v-1) =
      2*v-1+height v*(2*v-1)+(2*v-1) := by rw [Nat.add_mul];omega
  rw [bill,identity]
  split
  next f bad =>
    have low := (Plan.failedCount bad).2
    have no : ¬ ∃ xs, Valid p v xs := by
      rw [← Plan.existsBuild,bad];simp
    rw [impossible no]
    exact ⟨rfl,by dsimp only;omega⟩
  next s hit =>
    have low := (Plan.probeCount hit).2
    have mid := searchBudget p (profile hit) v
    have paid := Nat.le_trans mid.2 (Nat.mul_le_mul_right _ mid.1)
    have done : solve p v = atThreshold p (profile hit) v := by
      rw [solve]
      split
      next other eq => rw [hit] at eq;cases eq;rfl
      next _ eq => rw [hit] at eq;contradiction
    rw [done]
    dsimp only [atThreshold,Plan.solve]
    cases out : Plan.build (impose p (profile hit) (locate p (profile hit) v).gap) v with
    | error f =>
      have e := (Plan.failedCount out).2
      exact ⟨rfl,Nat.add_le_add (Nat.add_le_add low paid) e⟩
    | ok t =>
      have e := (Plan.probeCount out).2
      exact ⟨rfl,Nat.add_le_add (Nat.add_le_add low paid) e⟩

theorem counted (p : Budget) (v : Nat) : (bill p v).1 = exhaustive p v :=
  (fullBound p v).1.trans (equality p v)

end Regret

end RCompress.LZ.Reservation
