import RCompress.Algorithms.Reservation.GrowthOptional
import RCompress.Algorithms.Reservation.GrowthDictionaries

import RCompress.Formats.Deflate.TrainedWriter

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Raw
open RCompress.Deflate

theorem trained {ts : List Token} {xs h : Bytes} (s : Strategy)
    (batch width k : Nat) (valid : Expands Deflate.limits h ts xs) (budget : xs.length ≤ k)
    (tail : Bytes) :
    parse s batch .complete width 32768 h k (Training.raw ts ++ tail) = some (xs,tail) :=
  readIff.mpr ⟨budget,_,Training.stream valid,rfl⟩

theorem gzip {ts : List Token} {xs : Bytes} {header : Gzip.Header} (s : Strategy)
    (batch width k : Nat) (metadata : header.Valid) (valid : Expands Deflate.limits [] ts xs)
    (budget : xs.length ≤ k) :
    Members.decode s batch width k (Gzip.wrap header xs (Training.raw ts)) = some xs :=
  Members.wrapped s batch width k metadata (Training.stream valid) budget

theorem zlib {ts : List Token} {xs : Bytes} {preset : Option Bytes} (s : Strategy)
    (batch width k level : Nat) (valid : Expands Deflate.limits (preset.getD []) ts xs)
    (budget : xs.length ≤ k) :
    Wrapped.decode s batch width preset k (Zlib.wrap preset level xs (Training.raw ts)) = some xs :=
  Wrapped.decodeWrapped s batch width k level (Training.stream valid) budget

end Raw

end Scheduled
end RCompress.LZ.Reservation
