import RCompress.Cost.Reached

namespace RCompress.Wire.Machine.Refill.Problem

variable {σ α : Type} {p : Problem σ α} {out : List α} {tail : Bytes} {q : Nat}

/-- If an outer length is known, the final read can be shortened to
    that length with the same optimum number of refills. -/
theorem Stop.trim (fits : p.reader.Fits) (ok : p.Stop q) (ready : p.reader.Ready p.start)
    (done : p.reader.reference p.start p.input = .done out tail) :
    let endpoint := p.input.length - tail.length
    p.Path q endpoint ∧ ¬p.active endpoint := by
  have no : ¬p.active (p.input.length-tail.length) :=
    fun live => Nat.lt_irrefl _ (earlier_than done live)
  refine ⟨?_,no⟩
  have bound := (ok.ahead done ready).1
  have pos := suffix_bytes ready done
  cases q with
  | zero => rw [reach] at bound;omega
  | succ q =>
    have before := ok.earlier q (by omega)
    have small := earlier_than done before
    have old : p.Path q (p.reach q) := by
      have prev (k : Nat) (le : k ≤ q) : p.Path k (p.reach k) := by
        induction k with
        | zero => exact .origin
        | succ k ih =>
          exact .more (ih (by omega)) (possible fits (ok.earlier k (by omega)))
      exact prev q (Nat.le_refl _)
    have full := possible fits before
    rw [reach] at bound
    have cap := full.cap
    have space := full.space
    exact .more old ⟨before,small,by omega,by omega,by omega⟩

end RCompress.Wire.Machine.Refill.Problem
