import RCompress.Algorithms.Reservation.HistoryStrategies
import RCompress.Algorithms.Reservation.BatchCommit

import RCompress.Formats.Brotli.RollingFeed

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

structure Settings where
  policy : Strategy
  limit : Nat

def Settings.bound (q : Settings) (w : Nat) := min w q.limit

def Settings.plan (q : Settings) (w : Nat) := q.policy.plan (q.bound w)

/-- Only the delivered prefix must fit the global limit. A tentative
    instruction can still be examined before committing its output. -/
structure Aligned (q : Settings) (c : Buffer.Control) (w : Nat) (sent : Bytes)
    (b : Bank) (h : History) : Prop where
  base : Buffer.Holds ⟨c,b.tape.base⟩ (q.bound w) (q.plan w) sent
  paid : sent.length ≤ q.limit
  bytes : h.bytes.toList = sent ++ b.tape.out.toList
  delivered : b.delivered = sent.length
  recent : b.recent = h.recent

theorem initial (q : Settings) (w : Nat) :
    Aligned q (Buffer.init (q.plan w)) w [] {} {} :=
  ⟨q.policy.created (q.bound w),Nat.zero_le _,rfl,rfl,rfl⟩

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History}

theorem Aligned.size (ok : Aligned q c w sent b h) : b.size = h.bytes.size := by
  rw [Bank.size,ok.delivered,← Array.length_toList (xs := h.bytes),ok.bytes]
  simp

theorem Aligned.staged (ok : Aligned q c w sent b h) :
    Buffer.Staged c b.tape (q.bound w) (q.plan w) h.bytes.toList :=
  ⟨sent,ok.base,ok.bytes⟩

theorem Aligned.room (ok : Aligned q c w sent b h) :
    min w h.bytes.size ≤ b.tape.available ∧ b.tape.available ≤ h.bytes.size := by
  have paid := ok.paid
  have used : b.tape.base.used = min (q.bound w) sent.length := ok.base.size.2.2
  rw [Settings.bound] at used
  rw [← ok.size,Bank.size,ok.delivered,LZ.Tape.available,used]
  omega

theorem Aligned.prior (ok : Aligned q c w sent b h) (d : Nat) (small : d ≤ w) :
    b.prior d = h.prior d := by
  rw [Bank.prior,ok.size,History.prior]
  split
  next inRange =>
    have := ok.room
    rw [ok.staged.tape.reach (by omega),Array.length_toList,Array.getElem?_toList]
  next => rfl

theorem Aligned.add (ok : Aligned q c w sent b h) (xs : Bytes) :
    Aligned q c w sent (b.add xs) (h.put xs) :=
  ⟨ok.base,ok.paid,by simp only [History.put_list,Bank.add,LZ.Tape.out_append,ok.bytes,
    List.append_assoc],ok.delivered,ok.recent⟩

end RCompress.Brotli.Growth
