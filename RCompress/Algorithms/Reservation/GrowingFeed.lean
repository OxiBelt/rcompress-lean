import RCompress.Algorithms.Reservation.GrowthProgress

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

private def rebuild (c : Buffer.Control) (b : Bank) (next : Bank → State) :=
  let fresh := flush c b
  (fresh.1,next fresh.2)

/-- Only states that may read history again pay for a ring update. -/
def deliver (c : Buffer.Control) : State → Buffer.Control × State
  | .start ctx src ext => (c,.start ctx src ext)
  | .head e b => rebuild c b (.head e)
  | .payload e b f k => rebuild c b fun z => .payload e z f k
  | .body e b f code cats n => rebuild c b fun z => .body e z f code cats n
  | .done b w => (Buffer.init [],.done (retired b.size) w)

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}
    {flow : Flow q} {ref : Resume.Cursor}

theorem Mirrors.deliver (old : Mirrors q sent c u s) (paid : u.stored.size ≤ q.limit) :
    Mirrors q (sent++u.pending.toList) (Growth.deliver c u).1 (Growth.deliver c u).2 s := by
  cases old with
  | start => exact .start
  | head good => exact .head (good.flush paid)
  | payload good => exact .payload (good.flush paid)
  | body good => exact .body (good.flush paid)
  | done good => exact .done good.retire

theorem Live.deliver (ok : Live q c u) :
    Live q (Growth.deliver c u).1 (Growth.deliver c u).2 := by
  obtain ⟨fit,sent,s,old⟩ := ok
  have next := old.deliver fit
  rw [old.size] at fit
  exact ⟨by rw [next.size];exact fit,_,_,next⟩

def Flow.drain (flow : Flow q) : Flow q :=
  let fresh := deliver flow.control flow.state
  ⟨fresh.1,fresh.2,flow.suffix,flow.live.deliver⟩

theorem Tracks.drain (ok : Tracks sent flow ref) :
    Tracks (sent++flow.out.toList) flow.drain ref :=
  ⟨ok.1.deliver flow.live.1,ok.2⟩

theorem Flow.empty (flow : Flow q) : flow.drain.out = #[] := by
  rcases flow with ⟨c,u,bs,ok⟩
  cases u <;> rfl

theorem Flow.finish_drain (flow : Flow q) : flow.drain.finish = flow.finish := by
  rcases flow with ⟨c,u,bs,ok⟩
  cases u <;> rfl

theorem Flow.retire {b : Bank} (final : flow.state = .done b w) :
    flow.drain.state.stored.tape.base.cells = #[] ∧ flow.drain.control.pending = [] ∧
      flow.drain.suffix = flow.suffix ∧ flow.drain.state.stored.size = b.size := by
  simp only [Flow.drain,final,deliver]
  exact ⟨rfl,rfl,trivial,rfl⟩

end RCompress.Brotli.Growth
