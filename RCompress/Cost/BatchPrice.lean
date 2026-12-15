import RCompress.Algorithms.BatchQuote

namespace RCompress.Deflate.Describe.Finite
open RCompress.Deflate.Dynamic

def total (p : Prices) : List Batch → Option Nat
  | [] => some 0
  | b::bs => Joint.plus (Number.rate p b.value false b.size) (total p bs)

def price (p : Prices) (xs : List Nat) := total p (batches xs)

variable {p : Prices} {m : Metadata} {bs : List Batch} {xs : List Nat}

theorem planned (p : Prices) (bs : List Batch) :
    (send p bs).map Quote.price = total p bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [send,total,← ih]
    simp only [Number.rate,Number.quote]
    cases Number.solve p b.value false b.size <;> cases send p bs <;> rfl

theorem total_eq (cheap : p 18 ≤ 7) (small : Joint.LengthsOK bs) :
    total p bs = Joint.total p bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp small
    rw [total,Joint.total_cons,ih rest,Number.agrees h cheap]
    rfl

theorem exact (cheap : p 18 ≤ 7) (low : ∀ w ∈ xs, w < 16) :
    price p xs = (solve p xs).map Quote.price :=
  total_eq cheap (Joint.batch_values low)

theorem measure (p : Prices) (xs : List Nat) :
    (plan p xs).map Quote.price = price p xs := planned p _

theorem cost_eq (b : Books) (m : Metadata) :
    price (prices m) (b.literals++b.distances) =
      (DP.optimize m.alphabet none (b.literals++b.distances)).map List.length := by
  rw [exact (Number.bounded m 18) (small b),same_bill]

end RCompress.Deflate.Describe.Finite
