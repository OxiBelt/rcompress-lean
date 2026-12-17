import RCompress.Formats.Brotli.Snapshots.Order.AlphabetBridge

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

open Palette

def alignedOrder (u : Nat) (base vs : List UInt64) : Option (List Nat) :=
  if u = 0 then some (List.range base.length)
  else if vs.length % (8*u) = 0 then
    (synthesize base.length (Page.splitRows (8*u) (ranks base vs))).map fun c => c.rev.reverse
  else none

def alignedRow (u : Nat) (base vs : List UInt64) : Option Page.Ends.Compressed :=
  (alignedOrder u base vs).map fun order => Page.Ends.table u (arrange base order) vs

variable {base vs : List UInt64} {u : Nat}

theorem existsAligned (shape : u = 0 ∨ vs.length%(8*u) = 0)
    (small : base.length ≤ 16) (len : vs.length < 2^24) :
    ∃ order, alignedOrder u base vs = some order := by
  by_cases z : u = 0
  · simp [alignedOrder,z]
  · have pos : 0 < 8*u := by omega
    have room : Page.amount (8*u) (ranks base vs).length ≤ vs.length := by
      apply (Page.minimal pos).mpr
      rw [ranks,List.length_map]
      exact Nat.le_mul_of_pos_left _ pos
    have fit : (Page.splitRows (8*u) (ranks base vs)).length < 2^24 := by
      rw [Page.count];omega
    simp [alignedOrder,z,shape.resolve_left z,synthesize,small,fit]

theorem solvedOrder (ok : Represents base vs) {order : List Nat}
    (got : alignedOrder u base vs = some order) :
    order.Perm (List.range base.length) ∧
    Minimum u vs (Page.Ends.table u (arrange base order) vs) := by
  rw [alignedOrder] at got
  split at got
  next z =>
    cases got
    rw [z,original]
    exact ⟨List.Perm.refl _,oneTable ok⟩
  next nz =>
    split at got
    next fullLen =>
      obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp got
      have v := admitted (into ok) (by omega : 0 < 8*u)
      exact ⟨(exact v h).1,full ok (Nat.pos_of_ne_zero nz) fullLen h⟩
    next => contradiction

theorem solvedRow (ok : Represents base vs) {a : Page.Ends.Compressed}
    (built : alignedRow u base vs = some a) : Minimum u vs a := by
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp built
  exact (solvedOrder ok h).2

end Pages

end RCompress.Brotli.Snapshots.OrderDP
