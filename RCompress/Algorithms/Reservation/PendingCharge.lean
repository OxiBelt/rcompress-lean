import RCompress.Algorithms.Reservation.RepriceCredit

import RCompress.Pipeline.RollingAdvance

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}

theorem committed (ok : Aligned q c (capacity e) sent b h)
    {op : Instruction} {k : Nat} {effect : Resume.Effect}
    (yes : Resume.prepare e b.size k op = some effect) :
    ((b.add op.literals).commit e effect).size = b.size+(op.literals.length+effect.length) := by
  rw [(ok.issue yes).size,ok.size]
  exact Resume.commit_size _ (by rwa [← ok.size])

/-- A partial ring can use the existing commit-after-credit check.
    Its original proof for a full-capacity ring does not apply. -/
theorem advanceEq (live : Growth.Live q c u) (input : Bits) :
    Rolling.advance q.limit u input = Rolling.baseline q.limit u input := by
  obtain ⟨_,_,relation⟩ := live.2
  cases relation with
  | @body _ _ e b h f code cats k valid =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [advance,baseline,Rolling.read,Rolling.command,Nat.succ_ne_zero,↓reduceIte]
      cases (instruction e.context code cats b.recent (b.prior 1) (b.prior 2) (k+1)).run input with
      | none => rfl
      | some pair =>
        obtain ⟨op,r⟩ := pair
        simp only [Option.bind_eq_bind,Option.bind_some,attempt]
        split
        · cases hit : Resume.prepare e b.size (k+1) op with
          | none => rfl
          | some effect =>
            simp only [Option.bind_some,Option.pure_def,Rolling.progress,State.demand,State.stored,
              State.rank,Brotli.progress,committed valid hit,Nat.add_lt_add_iff_right]
            rfl
        · rfl
  | _ => rfl

end Study

end RCompress.Brotli.Growth
