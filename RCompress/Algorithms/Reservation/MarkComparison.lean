import RCompress.Algorithms.Reservation.MarkEffort

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

/-- These limits apply to the packed alternative. The separate
    reference fallback has its own table and probe costs. -/
def useMarks (p : Budget) (v words reads : Nat) : Bool :=
  space p v ≤ words && 2*priceLimit p v ≤ reads

def select (p : Budget) (v words reads : Nat) :=
  if useMarks p v words reads then solvePacked p v else Plan.solve p v

theorem choice (p : Budget) (v words reads : Nat) :
    select p v words reads = oracle p v := by
  simp [select,exactPacked,Plan.exactSolution]

variable {p : Budget} {v words reads : Nat}

theorem authorized (yes : useMarks p v words reads) :
    match buildPacked p v with
    | .ok m => m.bits.size ≤ words ∧ m.reads+(replay m).2 ≤ reads
    | .error e => e.words ≤ words ∧ e.reads ≤ reads := by
  simp only [useMarks,Bool.and_eq_true,decide_eq_true_eq] at yes
  cases status : buildPacked p v with
  | ok m =>
    obtain ⟨xs,best,eq,spaceOK⟩ := successSpace status
    have bill := billLimit best.1 (Nat.le_refl v)
    have work := (combined status).1
    exact ⟨Nat.le_trans spaceOK.2.2.2 yes.1,by omega⟩
  | error e =>
    obtain ⟨bad,_,xs,best,eq⟩ := obstruction status
    have le := (failure bad).2
    have bill := billLimit best.1 (by omega : e.stop.atSize-1 ≤ v)
    exact ⟨Nat.le_trans (failureSpace status).2.2.2 yes.1,by omega⟩

end Marks

end RCompress.LZ.Reservation
