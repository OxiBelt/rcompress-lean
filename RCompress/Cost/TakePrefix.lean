import RCompress.Cost.PacketCap

namespace RCompress.Wire.Machine
variable {σ α : Type} {m : Machine σ α} {c : Cursor σ} {xs tail : Bytes} {ts : List α}

/-- At completion, remove any unused whole bytes without changing
    the completed trace or the partial initial state. -/
theorem detach (ok : m.Ready c) (hit : m.reference c xs = .done ts tail) :
    ∃ used, xs = used++tail ∧ 0 < used.length ∧ m.reference c used = .done ts [] := by
  have short := suffix_bytes ok hit
  rw [← feed_eq ok,completed ok] at hit
  obtain ⟨front,pad,steps,len,eq⟩ := hit
  let n := xs.length-tail.length
  let used := xs.take n
  have length : used.length = n := by
    rw [show used = xs.take n from rfl,List.length_take,Nat.min_eq_left (by unfold n;omega)]
  have full : xs = used++xs.drop n := (List.take_append_drop n xs).symm
  rw [full,unpack_append,← List.append_assoc,← List.append_assoc] at eq
  have sizes := congrArg List.length eq
  simp only [List.length_append,unpack_length,List.length_drop,length] at sizes
  have same : (c.pending++unpack used).length = (front++pad).length := by
    rw [List.length_append,List.length_append,unpack_length,length]
    unfold n at *;omega
  obtain ⟨a,b⟩ := List.append_inj eq same
  refine ⟨used,full.trans (congrArg (used++·) (unpack_injective b)),by rw [length];unfold n;omega,?_⟩
  rw [← feed_eq ok,completed ok]
  exact ⟨_,_,steps,len,by simpa using a⟩

end RCompress.Wire.Machine

namespace RCompress.Deflate.Streaming
open LZ Wire

theorem Ready.used {c : Config} {s : Port} {h xs out tail : Bytes} {k : Nat}
    (ok : Ready c s h) (hit : feed c s xs = .done out k tail) :
    out.length+k = s.left ∧ tail.length < xs.length ∧
      out.length ≤ 1032*(xs.length-tail.length) := by
  obtain ⟨ts,read,legal,credit⟩ := Flow.closed ok.valid hit
  obtain ⟨data,rfl,pos,split⟩ := Machine.detach ok.valid.ready read
  rw [List.length_append,Nat.add_sub_cancel]
  exact ⟨credit,by omega,ok.emitted (t := s) legal (Or.inr split)⟩

end RCompress.Deflate.Streaming
