import RCompress.Algorithms.Reservation.HistoryStrategies
import RCompress.Algorithms.Reservation.BatchCommit

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

/-- Seed in one reservation step, retaining only addressable history.
    No intermediate ring holds the entire supplied byte list. -/
def seed (s : Strategy) (w : Nat) (h : Bytes) :=
  Batch.push (Buffer.create (s.plan w)) (retain w h).toArray

theorem seeded (s : Strategy) (w : Nat) (h : Bytes) :
    Holds (seed s w h) w (s.plan w) (retain w h) := by
  have ok := Batch.pushed (atStart (s.legal w)) (retain w h).toArray
  simpa only [seed,List.nil_append,List.toList_toArray] using ok

theorem retained (s : Strategy) (w : Nat) (h : Bytes) :
    (seed s w h).ring.retained = retain w h := by
  rw [(seeded s w h).retained]
  simp [retain, List.drop_drop]
  congr 1
  omega

theorem initEq (p : Limits) (h : Bytes) (k : Nat) :
    LZ.start p (retain p.window h) k = LZ.start p h k := by
  have eq := retain_append p.window h []
  simp only [List.append_nil] at eq
  simp only [LZ.start,eq]

end Scheduled
end RCompress.LZ.Reservation
