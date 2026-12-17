import RCompress.Algorithms.Reservation.BeginGrowth

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

def Live (q : Settings) (c : Buffer.Control) (u : State) :=
  u.stored.size ≤ q.limit ∧ ∃ sent s, Mirrors q sent c u s

structure Flow (q : Settings) where
  control : Buffer.Control
  state : State
  suffix : Bits
  live : Live q control state

def begin (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool) : Flow q :=
  ⟨Buffer.init [],.start ctx src ext,[],Nat.zero_le _,_,_,.start⟩

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}

theorem Live.step (ok : Live q c u) (hit : Rolling.read u bs = some (v,r))
    (fit : v.demand ≤ q.limit) : Live q (enter q u c v) v := by
  obtain ⟨sent,s,old⟩ := ok.2
  obtain ⟨t,_,next⟩ := old.step hit
  exact ⟨Nat.le_trans (demandCovers _) fit,sent,t,next⟩

theorem Live.shorter (ok : Live q c u) (hit : Rolling.read u bs = some (v,r))
    (gate : v.demand ≤ q.limit ∧ Rolling.progress u v bs r) :
    Prod.Lex (· < ·) (· < ·) (q.limit-v.stored.size+r.length,v.rank)
      (q.limit-u.stored.size+bs.length,u.rank) := by
  obtain ⟨sent,s,old⟩ := ok.2
  obtain ⟨t,read,next⟩ := old.step hit
  rw [next.demand,old.progress next] at gate
  rw [old.size,next.size,old.rank,next.rank]
  exact Resume.shorter read gate.1 gate.2

/-- A failed, non-progressing or over-budget step leaves its full
    input untouched, including any partial coding description. -/
def drive (q : Settings) (c : Buffer.Control) (u : State) (bs : Bits) (ok : Live q c u) :
    Flow q :=
  match hit : Rolling.read u bs with
  | none => ⟨c,u,bs,ok⟩
  | some (v,r) =>
    if gate : v.demand ≤ q.limit ∧ Rolling.progress u v bs r then
      drive q (enter q u c v) v r (ok.step hit gate.1)
    else ⟨c,u,bs,ok⟩
termination_by (q.limit-u.stored.size+bs.length,u.rank)
decreasing_by exact ok.shorter hit gate

def Flow.feed (flow : Flow q) (input : Bytes) : Flow q :=
  drive q flow.control flow.state (flow.suffix ++ unpack input) flow.live

end RCompress.Brotli.Growth
