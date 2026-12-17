import RCompress.Algorithms.Reservation.BoundaryEvent

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

/-- The reference byte array is a semantic witness. Instrumented
    execution stores lengths, even on paths that ultimately fail. -/
def history : Resume.Stage → Bytes
  | .start .. => []
  | .head _ h | .payload _ h .. | .body _ h .. | .done h => h.bytes.toList

variable {q p : Settings} {sent : Bytes} {f : Flow q} {g : Flow p} {r : Resume.Cursor}

theorem aligned (ok : Tracks sent f r) :
    history r.stage = sent ++ f.out.toList := by
  rcases f with ⟨c,u,bs,_⟩
  rcases r with ⟨s,rem⟩
  obtain ⟨relation,_⟩ := ok
  dsimp only [Flow.out,State.pending] at relation ⊢
  cases relation with
  | start => rfl
  | head good | payload good | body good | done good => exact good.bytes

theorem equal (ok : Tracks sent f r) : observed f = reference sent.length r := by
  have accepted : f.finish = r.finish.isSome := by
    rw [← ok.finish]
    split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.not_eq_true]
  rw [observed,reference,phaseEq ok.1,(countEq ok).1,(countEq ok).2,ok.2,accepted]

theorem uniform (left : Tracks sent f r) (right : Tracks sent g r) :
    observed f = observed g ∧ f.out = g.out ∧ f.suffix = g.suffix := by
  refine ⟨(equal left).trans (equal right).symm,?_,left.2.trans right.2.symm⟩
  exact Array.toList_inj.mp (List.append_cancel_left ((aligned left).symm.trans (aligned right)))

theorem feedPair (left : Tracks sent f r) (right : Tracks sent g r)
    (budget : p.limit = q.limit) (payload : Bytes) :
    observed (f.feed payload) = observed (g.feed payload) ∧
      (f.feed payload).out = (g.feed payload).out ∧
      (f.feed payload).suffix = (g.feed payload).suffix := by
  have b := right.feed payload
  rw [budget] at b
  exact uniform (left.feed payload) b

end Study

end RCompress.Brotli.Growth
