import RCompress.Cost.ShortCodes
import RCompress.Cost.PacketBill

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

def rate (n : Nat) := 258*(n/2) + n%2

structure Priced (s : Mode) (n out : Nat) : Prop where
  basic : out ≤ rate n
  literal : One s → 2 ≤ n → out < rate n
  paired : ¬One s → out ≤ 258*(n/2)

theorem idle (s : Mode) (n : Nat) : Priced s n 0 := by
  constructor
  · exact Nat.zero_le _
  · unfold rate;intros;omega
  · intro;exact Nat.zero_le _

theorem credit {s : Mode} {n m out used : Nat}
    (debit : used < rate n) (cost : out ≤ rate m) :
    Priced s (n+m) (used+out) := by
  unfold rate at debit cost
  constructor <;> first | (unfold rate; intros; omega) | (intros;omega)

theorem extend {s : Mode} {a : Action Mode Token} {n m out : Nat} (positive : 0 < n)
    (h : Weight s a n) (tail : Priced a.next m out) :
    Priced s (n+m) (Tape.output a.emit.toList + out) := by
  obtain ⟨next,emit⟩ := a
  cases emit with
  | none => exact credit (by change 0 < rate n;unfold rate;omega) tail.basic
  | some t =>
    cases t with
    | lit b =>
      change Priced s (n+m) (1+out)
      by_cases one : n = 1
      · obtain ⟨this,that⟩ := h one
        have le := tail.basic
        have extra := tail.literal that
        unfold rate at le extra
        constructor
        · unfold rate;omega
        · unfold rate;intros;omega
        · intro no;contradiction
      exact credit (by unfold rate;omega) tail.basic
    | copy d k =>
      change Priced s (n+m) (k+out)
      obtain ⟨high,lower,short⟩ := h
      by_cases two : n = 2
      · obtain ⟨u,v⟩ := short two
        have le := tail.paired v
        constructor
        · unfold rate;omega
        · intro;contradiction
        · intros;omega
      exact credit (by unfold rate;omega) tail.basic

theorem output_bound {rule : Rule} (s : Control) (bs : Bits) (ok : Bounded rule s) :
    Priced s.mode bs.length (Tape.output ((parser rule).drain s bs).output) := by
  cases hit : (parser rule).read s bs with
  | none => rw [Machine.no_read hit];exact idle _ _
  | some v =>
    obtain ⟨a,r⟩ := v
    obtain ⟨head,step,eq⟩ := ((parser rule).exact _ _ _ _).mp hit
    have priced := output_bound a.next r (bounded rule ok step)
    obtain ⟨u,take,rfl⟩ := step
    rw [Machine.one hit]
    simp only [Machine.Batch.prepend,Tape.bytes_append]
    have len := congrArg List.length eq
    rw [List.length_append] at len
    rw [len]
    exact extend (step_bound take).2.1 (weight ok.2 take) priced
termination_by bs.length
decreasing_by apply Machine.shrink;assumption

theorem paired_bound {rule : Rule} {s : Control} {bs : Bits} (ok : Bounded rule s)
    (wide : 2 ≤ bs.length) :
    Tape.output ((parser rule).drain s bs).output ≤ 258*(bs.length/2) := by
  have priced := output_bound s bs ok
  by_cases has : One s.mode
  · have := priced.literal has wide
    unfold rate at this;omega
  exact priced.paired has

end RCompress.Deflate.Live
