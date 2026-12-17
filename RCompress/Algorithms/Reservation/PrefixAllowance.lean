import RCompress.Algorithms.Reservation.ReaderPolicies

import RCompress.Formats.Brotli.Resume.Credit

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

variable {k l : Nat} {r : Resume.Cursor} {out : Bytes}

/-- Changing credit can change the pause point on malformed input.
    A successful completion supplies the missing hypothesis. -/
theorem move {x tail : Bytes} (safe : r.stage.demand ≤ k)
    (accepted : (r.feed k (x++tail)).finish = some out) (fit : out.length ≤ l) :
    r.feed l x = r.feed k x ∧ (r.feed k x).stage.demand ≤ k := by
  have old : Resume.Delivered k r x (r.feed k x) :=
    (Resume.delivered_iff safe).mp (Resume.fastFeed_eq ..)
  rw [Resume.Cursor.feed_append] at accepted
  obtain ⟨next,transfer⟩ := Resume.Cursor.reprice old accepted fit
  exact ⟨(Resume.fastFeed_eq ..).symm.trans ((Resume.delivered_iff next).mpr transfer),old.2.1⟩

theorem adjust (parts : List Bytes) (safe : r.stage.demand ≤ k)
    (accepted : (r.feed k parts.flatten).finish = some out) (fit : out.length ≤ l) :
    events l r parts = events k r parts := by
  induction parts generalizing r with
  | nil => rfl
  | cons packet parts ih =>
    rw [List.flatten_cons] at accepted
    obtain ⟨eq,ok⟩ := move safe accepted fit
    rw [Resume.Cursor.feed_append] at accepted
    rw [events,events,eq,ih ok accepted]

end Study

end RCompress.Brotli.Growth
