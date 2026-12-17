import RCompress.Algorithms.Reservation.GrowingCursor

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

inductive Corresponds (q : Settings) (sent : Bytes) (c : Buffer.Control) (u : State) :
    Option (State × Bits) → Option (Resume.Stage × Bits) → Prop where
  | miss : Corresponds q sent c u none none
  | step {v s rest} : Mirrors q sent (enter q u c v) v s →
      Corresponds q sent c u (some (v,rest)) (some (s,rest))

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}

theorem Aligned.instruction (ok : Aligned q c (capacity e) sent b h)
    (code : Coding) (cats : Categories) (k : Nat) :
    Brotli.instruction e.context code cats b.recent (b.prior 1) (b.prior 2) k =
      plan e code cats h k := by
  rw [plan,ok.recent,ok.prior 1 (by unfold capacity;omega),
    ok.prior 2 (by unfold capacity;omega)]

theorem coded (ok : Aligned q c (capacity e) sent b h)
    (last : Bool) (code : Coding) (cats : Categories) (k : Nat) (bs : Bits) :
    Corresponds q sent c (.body e b last code cats k)
      (Rolling.command e b last code cats k bs) (Resume.readBody e h last code cats k bs) := by
  simp only [Rolling.command,Resume.readBody,ok.instruction]
  split
  · split
    · exact .step (Mirrors.close ok last)
    · exact .miss
  · cases (plan e code cats h k).run bs with
    | none => exact .miss
    | some result =>
      obtain ⟨op,rest⟩ := result
      simp only [Option.bind_eq_bind,Option.bind_some,handoff,← Resume.refine_issue,ok.size]
      split
      · cases hit : Resume.prepare e h.bytes.size k op with
        | none => exact .miss
        | some effect =>
          simp only [Option.map_some,Option.bind_some,Option.pure_def,Resume.commit_size h hit,
            Nat.add_sub_cancel_left]
          exact .step (.body (ok.issue (by rw [ok.size];exact hit)))
      · exact .miss

end RCompress.Brotli.Growth
