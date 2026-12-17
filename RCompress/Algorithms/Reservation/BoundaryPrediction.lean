import RCompress.Algorithms.Reservation.MaterializedCost

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

variable {q p : Settings} {sent : Bytes} {f : Flow q} {g : Flow p} {r : Resume.Cursor}

theorem charged (f : Flow q) :
    actual f.state f.drain.state = predict q (observed f) := by
  obtain ⟨c,u,bs,fit,sent,s,ok⟩ := f
  cases ok with
  | start | done => rfl
  | head good | payload good | body good =>
    exact transfer good fit _ _

theorem quoted (ok : Tracks sent f r) :
    actual f.state f.drain.state = predict q (reference sent.length r) := by
  rw [charged,equal ok]

theorem reprice (left : Tracks sent f r) (right : Tracks sent g r)
    (budget : p.limit = q.limit) (payload : Bytes) :
    let next := g.feed payload
    actual next.state next.drain.state = predict p (observed (f.feed payload)) := by
  rw [(feedPair left right budget payload).1]
  exact charged _

theorem inactive {f : Flow q} (terminal : phase f.state = .closed ∨ phase f.state = .unopened) :
    actual f.state f.drain.state = zero := by
  rcases terminal with endState|startState
  · rw [actual,endState]
  · rw [actual,startState]

end Study

end RCompress.Brotli.Growth
