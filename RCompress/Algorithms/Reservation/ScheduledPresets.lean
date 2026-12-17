import RCompress.Algorithms.Reservation.ScheduledProfile

import RCompress.Formats.Zstd.Dict.DictEcho

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

def usingDictionary (s : Strategy) (rule : WindowRule) (credit : Nat) (dict wire : Bytes) :
    Option Bytes := do
  let loaded ← Zstd.readDictionary rule dict
  Frames.decode s (Dict.policy loaded rule) credit wire

theorem delivered (s : Strategy) (rule : WindowRule) (credit : Nat)
    (dict : Bytes) (parts : List Bytes) :
    usingDictionary s rule credit dict parts.flatten = Dict.recover rule credit dict parts := by
  simp only [usingDictionary,Dict.recover,Frames.agreesPackets]

theorem echo {id distance n : Nat} {data dict wire : Bytes} {hash : Bool}
    (hit : Dict.Echo.build id distance n data hash = some (dict,wire))
    (s : Strategy) (rule : WindowRule) (credit : Nat) :
    usingDictionary s rule credit dict wire = some (Dict.Echo.target data distance n) ↔
      n ≤ credit := by
  have eq := delivered s rule credit dict [wire]
  simp only [List.flatten_singleton] at eq
  rw [eq]
  exact (Dict.Echo.delivered hit).2.2 _ _ _ (by simp)

end Frames

end Scheduled
end RCompress.LZ.Reservation
