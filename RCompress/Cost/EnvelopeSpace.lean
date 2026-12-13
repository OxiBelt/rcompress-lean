import RCompress.Cost.TakePrefix
import RCompress.Pipeline.SealedSpec

namespace RCompress.Envelope
open Wire Deflate

variable {σ α τ : Type}

def Charge (budget : σ → Nat) (left size : Nat) : Result σ → Prop
  | .error _ => True
  | .more out t => out.length + budget t = left ∧ out.length ≤ 1032*size
  | .done out k tail =>
    out.length + k = left ∧ tail.length ≤ size ∧ out.length ≤ 1032*(size-tail.length)

theorem Charge.weaken {budget : σ → Nat} {left n m : Nat} {r : Result σ}
    (x : Charge budget left n r) (le : n ≤ m) : Charge budget left m r := by
  cases r <;> simp only [Charge] at * <;> omega

theorem Charge.map {budget : σ → Nat} {left size : Nat} {r : Result σ}
    (v : Charge budget left size r) (f : σ → α) (b : α → Nat)
    (same : ∀ s, b (f s) = budget s) : Charge b left size (r.map f) := by
  cases r <;> simp only [Result.map,Charge,same] at * <;> assumption

namespace Body

def credit : Body τ → Nat
  | .active _ u _ => u.left
  | .trailer k _ => k

theorem trailer_charge (k : Nat) (expected xs : Bytes) :
    Charge (credit (τ := τ)) k xs.length (check k expected xs) := by
  induction expected generalizing xs with
  | nil => simp [check,Charge]
  | cons b bs ih =>
    cases xs with
    | nil => simp [check,Charge,credit]
    | cons x xs =>
      rw [check]
      split
      · exact (ih xs).weaken (by simp)
      · trivial

theorem added_charge {k left n size : Nat} {out : Bytes} {r : Result (Body τ)}
    (initial : out.length+k = left) (le : n ≤ size)
    (limit : out.length ≤ 1032*(size-n)) (check : Charge credit k n r) :
    Charge credit left size (r.add out) := by
  cases r with
  | error => trivial
  | more =>
    simp only [Result.add,Charge,List.length_append] at *
    omega
  | done =>
    simp only [Result.add,Charge,List.length_append] at *
    omega

theorem charged (p : Seal τ) {s : Body τ} (ok : s.valid) (xs : Bytes) :
    Charge credit s.credit xs.length (feed p s xs) := by
  cases s with
  | trailer => exact trailer_charge ..
  | active c u stamp =>
    obtain ⟨h,ready⟩ := ok
    rw [feed,credit]
    cases got : Streaming.feed c u xs with
    | error => trivial
    | more data next =>
      have cap := ready.more_cap got
      have bal := (ready.continue_ok got).2.1
      simp only [deliver,Charge,credit]
      omega
    | done out k rest =>
      obtain ⟨balance,lt,bound⟩ := ready.used got
      exact added_charge balance (Nat.le_of_lt lt) bound (trailer_charge ..)

end Body

namespace Wrapper

def credit : Port σ α (Body τ) → Nat
  | .scan _ left => left
  | .run v => v.credit

theorem charged (w : Wrapper σ α τ) {s : Port σ α (Body τ)}
    (ok : w.machine.valid s) (xs : Bytes) :
    Charge credit (credit s) xs.length (w.machine.feed s xs) := by
  cases s with
  | run v =>
    exact (Body.charged w.integrity (s := v) ok xs).map Port.run credit (fun _ => rfl)
  | scan pending k =>
    rw [Setup.feed]
    have count := w.header.cost pending xs
    change Charge credit k xs.length (w.machine.finish k (w.header.feed pending xs))
    cases hit : w.header.feed pending xs with
    | mk g rest =>
      rw [hit] at count
      cases g with
      | reject => trivial
      | need => simp [Setup.finish,Charge,credit]
      | accept x =>
        have charge := Body.charged w.integrity
          (Body.initial w.integrity (w.params x) (w.history x) k) rest
        exact (charge.map Port.run credit (fun _ => rfl)).weaken (by dsimp only at count;omega)

end Wrapper
end RCompress.Envelope
