import RCompress.Cost.TrimmedCounts

namespace RCompress.Deflate.Describe.Number.Cut

def total (p : Prices) : List Batch → Option Nat
  | [] => some 0
  | b::bs => Joint.plus (rate p b.value false b.size) (total p bs)

def price (p : Prices) (xs : List Nat) := total p (batches xs)

theorem same (p : Prices) (bs : List Batch) : total p bs = Finite.total p bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [total,rate_eq,ih,Finite.total]

theorem quoted {p : Prices} {xs : List Nat} (cheap : p 18 ≤ 7) (low : ∀ w ∈ xs, w < 16) :
    price p xs = (Describe.solve p xs).map Quote.price := by
  rw [price,same]
  exact Finite.exact cheap low

theorem prediction (b : Dynamic.Books) (m : Dynamic.Metadata) :
    price (prices m) (b.literals++b.distances) =
      (Dynamic.DP.optimize m.alphabet none (b.literals++b.distances)).map List.length := by
  rw [price,same]
  exact Finite.cost_eq b m

end RCompress.Deflate.Describe.Number.Cut
