import RCompress.Algorithms.Reservation.GrowthZlib

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Wrapped
theorem readIff {s : Strategy} {batch width k : Nat} {dict : Option Bytes}
    {xs out rest : Bytes} :
    read s batch width dict k xs = some (out,rest) ↔
      out.length ≤ k ∧ ∃ front, Zlib.Stream dict out front ∧ xs = front ++ rest := by
  rw [same,Zlib.read_iff]

theorem decodeWrapped {dict : Option Bytes} {xs raw : Bytes}
    (s : Strategy) (batch width k level : Nat)
    (valid : Deflate.Stream .complete 32768 (dict.getD []) xs raw) (budget : xs.length ≤ k) :
    decode s batch width dict k (Zlib.wrap dict level xs raw) = some xs :=
  exact.mpr ⟨budget,Zlib.wrap_valid level valid⟩

theorem withPreset {xs : Bytes} {ts : List Token} (dict : Bytes)
    (s : Strategy) (batch width k level : Nat) (valid : Expands Deflate.limits dict ts xs)
    (budget : xs.length ≤ k) :
    decode s batch width (some dict) k
      (Zlib.wrap (some dict) level xs (Deflate.select xs ts)) = some xs :=
  decodeWrapped s batch width k level (Deflate.selected_valid valid) budget

end Wrapped

end Scheduled
end RCompress.LZ.Reservation
