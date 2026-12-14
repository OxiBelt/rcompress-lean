import RCompress.Cost.MixTicket
import RCompress.Cost.DebitBound

namespace RCompress.Deflate.Screen
open Wire PrefixCode LZ RCompress.Deflate.Dynamic

variable {b : Books} {ts : List Token} {hdr code : Bits} {x : UInt8}

theorem spread (q : Nat) (ready : Ready b.ll b.dd ts)
    (cap : ∀ t ∈ ts, ff t ≤ feeAt b t+q) :
    (body fixedLL fixedD ts).length + (b.ll.word 256).length ≤
    (body b.ll b.dd ts).length + 7 + ts.length*q := by
  induction ts with
  | nil =>
    have endCode : (fixedLL.word 256).length = 7 := by decide +kernel
    simp only [body,emit,endCode,List.length_nil,Nat.zero_mul];omega
  | cons t ts ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp cap
    have rest := ih (ready_cons.mp ready).2 tail
    rw [body,body,List.length_append,List.length_append,List.length_cons,Nat.succ_mul]
    unfold ff feeAt at one
    omega

theorem leading (ok : HeaderSpec .complete b hdr)
    (codeOk : BodySpec b.ll b.dd (.lit x::ts) code) (small : ts.length ≤ 8) :
    (body fixedLL fixedD (.lit x::ts)).length ≤ hdr.length+code.length := by
  obtain ⟨admitted,rfl⟩ := body_encoding.mp codeOk
  obtain ⟨lit,rest⟩ := ready_cons.mp admitted
  have limit := ok.complete_minimum.2.1
  have cost := (literal b x).1
  let q := (hdr.length+(b.ll.word 256).length + feeAt b (.lit x) - (7+ff (.lit x)))/8
  have cap : ∀ t ∈ ts, ff t ≤ feeAt b t+q := by
    intro t mem
    have := eight (x := x) ok lit (rest.2 _ mem)
    unfold q;omega
  have price := spread q rest cap
  have room := Nat.mul_le_mul_right q small
  rw [body,body,List.length_append,List.length_append]
  change ff (.lit x) + _ ≤ hdr.length + (feeAt b (.lit x) + _)
  unfold q at room price
  omega

theorem nine {input : Bytes} {p : Limits} (valid : Expands p [] ts input)
    (h : HeaderSpec .complete b hdr) (run : BodySpec b.ll b.dd ts code)
    (cap : ts.length ≤ 9) : (body fixedLL fixedD ts).length ≤ hdr.length+code.length := by
  cases ts with
  | nil => exact small h run (by simp)
  | cons t ts =>
    rw [List.length_cons] at cap
    cases t with
    | lit x => exact leading h run (by omega)
    | copy d n =>
      obtain ⟨_,_,step,_⟩ := expands_cons.mp valid
      have low := step.2.2.1
      have high := step.2.2.2.1
      simp at high
      omega

end RCompress.Deflate.Screen
