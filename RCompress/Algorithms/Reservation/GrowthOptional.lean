import RCompress.Algorithms.Reservation.GrowthGzip

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Members
theorem wrapped {header : Gzip.Header} {raw xs : Bytes} (s : Strategy)
    (batch width k : Nat) (valid : header.Valid)
    (body : Deflate.Stream .complete 32768 [] xs raw) (budget : xs.length ≤ k) :
    decode s batch width k (Gzip.wrap header xs raw) = some xs :=
  exact.mpr ⟨budget,(Gzip.wrap_spec valid body).file⟩

theorem prepend {header : Gzip.Header} {raw xs extra more : Bytes} (s : Strategy)
    (batch width k : Nat) (valid : header.Valid)
    (body : Deflate.Stream .complete 32768 [] xs raw)
    (tail : Gzip.Many more extra) (budget : (xs++more).length ≤ k) :
    decode s batch width k (Gzip.wrap header xs raw ++ extra) = some (xs++more) := by
  have m := Gzip.wrap_spec valid body
  apply exact.mpr
  refine ⟨budget,?_,.cons m tail⟩
  have low := m.minimum
  intro h
  have eq := congrArg List.length h
  rw [List.length_append,List.length_nil] at eq
  omega

end Members

end Scheduled
end RCompress.LZ.Reservation
