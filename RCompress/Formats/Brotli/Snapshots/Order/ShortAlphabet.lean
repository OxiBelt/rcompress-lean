import RCompress.Formats.Brotli.Snapshots.Order.ShortOracle
import RCompress.Formats.Brotli.Snapshots.Order.AlphabetBridge

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

open Palette

def fixed (v : Policy) (u : Nat) (base vs : List UInt64) : Option Page.Ends.Compressed :=
  if u = 0 then some (Page.Ends.table 0 base vs)
  else (orderFor v base.length u (ranks base vs)).map fun r =>
    Page.Ends.table u (arrange base r.order) vs

variable {u : Nat} {base vs : List UInt64} {v : Policy} {a : Page.Ends.Compressed}

theorem built (ok : Represents base vs) (got : fixed v u base vs = some a) : Minimum u vs a := by
  rw [fixed] at got
  split at got
  next z =>
    cases got
    rw [z];exact oneTable ok
  next =>
    obtain ⟨r,h,rfl⟩ := Option.map_eq_some_iff.mp got
    exact Pages.all ok (sound (into ok) h).2.1 (minimum (into ok) h)

theorem existsFixed (v : Policy) (u : Nat) (small : base.length ≤ 16)
    (len : vs.length ≤ 32768) : ∃ row, fixed v u base vs = some row := by
  by_cases zero : u = 0
  · simp [fixed,zero]
  · have legal := fits (Nat.pos_of_ne_zero zero) small
      (show (ranks base vs).length ≤ 32768 by simpa [ranks])
    simp [fixed,zero,orderFor,legal]

theorem fixedLookup (ok : Represents base vs) (got : fixed v u base vs = some a) (i : Nat) :
    a.lookup i = vs[i]? := (built ok got).1 i

theorem fixedPrice (ok : Represents base vs) (got : fixed v u base vs = some a)
    {other : List UInt64} (valid : Represents other vs) :
    a.bytes ≤ (Page.Ends.table u other vs).bytes := (built ok got).2 other valid

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
