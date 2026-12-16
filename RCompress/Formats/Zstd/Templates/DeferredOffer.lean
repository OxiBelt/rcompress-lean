import RCompress.Formats.Zstd.Templates.PairedSection

namespace RCompress.Zstd.Templates
open Wire Huffman

namespace Plan

def price (p : Plan) (n : Nat) :=
  let overhead := if p.fresh then
    (Alternating.quote (Reduction.selected (Reduction.group p.origin))
      (Pairs.weights p.origin)).getD 0 else 0
  Literals.fee n + (overhead + size n)

def offer (p : Plan) (xs : Bytes) : Literals.Offer :=
  ⟨p.price xs.length,some (Pairs.book p.origin),fun _ => p.write xs⟩

def improve (p : Plan) (xs : Bytes) (base : Literals.Offer) :=
  if p.price xs.length < base.size then p.offer xs else base

theorem precise (p : Plan) (n : Nat) : p.price n = p.bill n := by
  rw [price,bill,overhead,tree]
  simp only [Alternating.price,Reduction.fastHeader]
  cases p.fresh <;> cases Alternating.render (Reduction.selected (Reduction.group p.origin))
    (Pairs.weights p.origin) <;> rfl

theorem size (p : Plan) (xs : Bytes) (base : Literals.Offer) :
    (p.improve xs base).size = min base.size (p.bill xs.length) := by
  rw [improve,precise]
  split
  next low => rw [Nat.min_eq_right (Nat.le_of_lt low)];exact precise ..
  next high => rw [Nat.min_eq_left (by omega)]

theorem safe {p : Plan} {old : Option Book} {xs : Bytes} {base : Literals.Offer}
    (ok : p.valid old xs) (valid : base.Valid old xs) (cap : xs.length ≤ 131072) :
    (p.improve xs base).Valid old xs := by
  rw [improve]
  split
  next cheap =>
    exact ⟨spec ok cap,(length p xs).trans (precise p _).symm,
      Nat.le_trans (Nat.le_of_lt cheap) valid.2.2⟩
  next => exact valid

end Plan

end RCompress.Zstd.Templates
