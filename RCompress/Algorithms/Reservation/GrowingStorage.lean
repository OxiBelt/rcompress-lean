import RCompress.Algorithms.Reservation.GrowingFeed

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

/-- Component bounds. The schedule charges serial growth even if a
    packet transfer skips a series of smaller replacements. -/
def Space (q : Settings) (w : Nat) (c : Buffer.Control) (b : Bank) :=
  let ring := b.tape.base
  ring.cells.size ≤ q.bound w ∧ ring.cells.size ≤ 2*ring.used ∧
    ring.used ≤ min w b.delivered ∧ c.pending.length ≤ (q.bound w).log2+2 ∧
    c.bill.peak ≤ 3*ring.used ∧ c.bill.writes ≤ 4*ring.used

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}

theorem Aligned.space (ok : Aligned q c w sent b h) : Space q w c b := by
  have ⟨cap,top,price⟩ := ok.reserved
  have queue : c.pending.length ≤ (q.bound w).log2+2 := by
    have width : (q.plan w).length ≤ (q.bound w).log2+2 := q.policy.depth _
    obtain ⟨past,_,eq,_⟩ := ok.base.1
    change q.plan w = c.pending.reverse ++ past at eq
    rw [eq,List.length_append,List.length_reverse] at width
    omega
  have paid := ok.paid
  have dom : min w sent.length ≤ q.bound w := by unfold Settings.bound;omega
  dsimp only [Space]
  rw [ok.used,ok.delivered]
  refine ⟨top,?_,Nat.le_refl _,queue,?_⟩
  · rw [cap,price]
    rcases Nat.eq_zero_or_pos (min w sent.length) with z|pos
    · rw [z,LZ.Reservation.zero];exact Nat.le_refl _
    · exact (q.policy.budget pos dom).1
  · rw [price]
    rcases Nat.eq_zero_or_pos (min w sent.length) with z|pos
    · rw [z,LZ.Reservation.zero];exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact (q.policy.budget pos dom).2

theorem Mirrors.space (ok : Mirrors q sent c u s) :
    Space q u.window c u.stored ∧ u.stored.delivered = sent.length := by
  cases ok with
  | start => exact ⟨by simp [Space,State.stored,LZ.Ring.create,Buffer.init,LZ.Reservation.empty],rfl⟩
  | head good | payload good | body good => exact ⟨good.space,good.delivered⟩
  | done final =>
    cases final with
    | live good => exact ⟨good.space,good.delivered⟩
    | free => simp [Space,State.stored,retired,LZ.Ring.create,Buffer.init,LZ.Reservation.empty]

theorem Flow.space (f : Flow q) :
    Space q f.state.window f.control f.state.stored ∧
    f.state.stored.delivered + f.out.size ≤ q.limit ∧
    f.drain.state.stored.delivered = f.state.stored.size := by
  obtain ⟨sent,s,ok⟩ := f.live.2
  have fresh := (ok.deliver f.live.1).space.2
  exact ⟨ok.space.1,f.live.1,by
    change (deliver f.control f.state).2.stored.delivered = _
    rw [fresh,List.length_append,Array.length_toList,Bank.size,ok.space.2];rfl⟩

end RCompress.Brotli.Growth
