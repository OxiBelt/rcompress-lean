import RCompress.Algorithms.Reservation.ScheduledSingle

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

def decode (s : Strategy) (p : Policy) (k : Nat) (xs : Bytes) : Option Bytes := do
  if xs = [] then none else
    let frames ← Zstd.readSeries (xs.length/8) xs
    concatenate (frame s p) k frames

theorem decodeEq (s : Strategy) (p : Policy) :
    Frames.decode s p = Zstd.decode p := by
  funext k xs
  rw [Frames.decode,frameEq,Zstd.decode]

theorem exact (s : Strategy) (p : Policy) : Bounded (Frames.decode s p) (Zstd.Stream p) := by
  rw [decodeEq];exact Zstd.decode_iff p

theorem independent (a b : Strategy) (p : Policy) :
    Frames.decode a p = Frames.decode b p := by rw [decodeEq,decodeEq]

theorem join {s : Strategy} {p : Policy} {xs ys a b : Bytes} {k l credit : Nat}
    (left : Frames.decode s p k xs = some a) (right : Frames.decode s p l ys = some b)
    (room : a.length+b.length ≤ credit) :
    Frames.decode s p credit (xs++ys) = some (a++b) := by
  have first := ((exact s p) _ _ _).mp left
  have second := ((exact s p) _ _ _).mp right
  exact ((exact s p) _ _ _).mpr ⟨stream_join first.1 second.1,by rwa [List.length_append]⟩

end Frames

end Scheduled
end RCompress.LZ.Reservation
