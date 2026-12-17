import RCompress.Algorithms.Reservation.CursorMotion

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}
    {d : Buffer.Control}

theorem follow (live : Growth.Live q c u) (next : step q c u bs = .next d v r) :
    Growth.Live q d v := by
  obtain ⟨read,fit,_,rfl⟩ := go live next
  exact live.step read fit

theorem decreases (live : Growth.Live q c u) (next : step q c u bs = .next d v r) :
    Prod.Lex (· < ·) (· < ·) (q.limit-v.stored.size+r.length,v.rank)
      (q.limit-u.stored.size+bs.length,u.rank) := by
  obtain ⟨read,fit,progress,_⟩ := go live next
  exact live.shorter read ⟨fit,progress⟩

theorem stay (live : Growth.Live q c u) (wait : step q c u bs = .wait v r) :
    Growth.Live q c v := (stop live wait).1 ▸ live

def run (q : Settings) (c : Buffer.Control) (u : State) (bs : Bits)
    (live : Growth.Live q c u) : Flow q :=
  match hit : step q c u bs with
  | .wait v r => ⟨c,v,r,stay live hit⟩
  | .next d v r => run q d v r (follow live hit)
termination_by (q.limit-u.stored.size+bs.length,u.rank)
decreasing_by exact decreases live hit

theorem runEq (q : Settings) (c : Buffer.Control) (u : State) (bs : Bits)
    (live : Growth.Live q c u) : run q c u bs live = drive q c u bs live := by
  rw [run]
  split
  next v r wait =>
    obtain ⟨rfl,rfl,eq⟩ := stop live wait
    exact eq.symm
  next d v r hit =>
    rw [runEq]
    obtain ⟨read,fit,progress,rfl⟩ := go live hit
    conv => rhs;rw [drive]
    split
    next miss => rw [read] at miss;contradiction
    next got =>
      rw [read] at got
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
      split
      · rfl
      next no => exact False.elim (no ⟨fit,progress⟩)
termination_by (q.limit-u.stored.size+bs.length,u.rank)
decreasing_by apply decreases live;assumption

def receive (f : Flow q) (xs : Bytes) :=
  run q f.control f.state (f.suffix ++ unpack xs) f.live

theorem receiveEq (f : Flow q) (xs : Bytes) : receive f xs = f.feed xs := runEq ..

end Study

end RCompress.Brotli.Growth
