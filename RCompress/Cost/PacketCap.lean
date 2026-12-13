import RCompress.Cost.Inflation
import RCompress.Cost.PortBounds

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

theorem unit_cap {rule : Rule} {s : Control} {a : Action Control Token} {bs : Bits}
    (ok : Bounded rule s) (move : (parser rule).takes s a bs) :
    Tape.output a.emit.toList ≤ 258 := by
  obtain ⟨⟨next,t⟩,take,rfl⟩ := move
  have bound := weight ok.2 take
  change Tape.output t.toList ≤ 258
  cases t with
  | none => exact Nat.zero_le _
  | some t =>
    cases t with
    | lit => exact Nat.le_succ_of_le (by change 1 ≤ 257;omega)
    | copy => exact bound.1

theorem bytes_bound {rule : Rule} {s : Machine.Cursor Control} (ok : Bounded rule s.state)
    (ready : (parser rule).Ready s) (xs : Bytes) :
    Tape.output ((parser rule).drain s.state (s.pending ++ unpack xs)).output ≤ 1032*xs.length := by
  cases hit : (parser rule).read s.state (s.pending ++ unpack xs) with
  | none => rw [Machine.no_read hit];exact Nat.zero_le _
  | some v =>
    obtain ⟨a,r⟩ := v
    have short := Machine.fresh ready.2.1 hit
    rw [unpack_length] at short
    obtain ⟨head,take,_⟩ := ((parser rule).exact ..).mp hit
    have first := unit_cap ok take
    have next := bounded rule ok take
    rw [Machine.one hit]
    simp only [Machine.Batch.prepend,Tape.bytes_append]
    by_cases wide : 2 ≤ r.length
    · have := paired_bound next wide;omega
    · have := (output_bound a.next r next).basic
      unfold rate at this;omega

end RCompress.Deflate.Live

namespace RCompress.Deflate.Streaming
open Wire LZ

variable {c : Config} {s t : Port} {h xs out tail : Bytes} {k : Nat}

theorem Ready.emitted {ts : List Token} (ok : Ready c s h) (exp : Expands (Fused.policy c.window) h ts out)
    (mode : (reader c).reference s.mark.cursor xs = .more ts t.mark.cursor ∨
      (reader c).reference s.mark.cursor xs = .done ts tail) :
    out.length ≤ 1032*xs.length := by
  have le := Live.bytes_bound ok.control ok.valid.ready xs
  rw [← Tape.output_eq exp]
  have eq : ts = ((reader c).drain s.mark.cursor.state (s.mark.cursor.pending++unpack xs)).output := by
    unfold Machine.reference Machine.finish at mode
    split at mode
    · rcases mode with x|x
      · contradiction
      · injection x with same _;exact same.symm
    split at mode
    · rcases mode with x|x
      · injection x with same _;exact same.symm
      · contradiction
    rcases mode with x|x <;> contradiction
  rw [eq];exact le

theorem Ready.more_cap (ok : Ready c s h) (hit : feed c s xs = .more out t) :
    out.length ≤ min s.left (1032*xs.length) := by
  obtain ⟨_,read,valid⟩ := Flow.kept ok.valid hit
  have := (ok.continue_ok hit).2.1
  exact Nat.le_min.mpr ⟨by omega,ok.emitted (tail := []) valid (Or.inl read)⟩

theorem Ready.done_cap (ok : Ready c s h) (hit : feed c s xs = .done out k tail) :
    out.length ≤ min s.left (1032*xs.length) := by
  obtain ⟨_,read,valid,balance⟩ := Flow.closed ok.valid hit
  exact Nat.le_min.mpr ⟨by omega,ok.emitted (t := s) valid (Or.inr read)⟩

end RCompress.Deflate.Streaming
