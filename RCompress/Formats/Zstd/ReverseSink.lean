import RCompress.Core.Descending
import RCompress.Formats.Zstd.Reverse

namespace RCompress.Wire.Descending

def start (n : Nat) : Descending := drain ⟨⟨1,padding (n+1)+1⟩,[]⟩

theorem initial (n : Nat) :
    (start n).Ready ∧ (start n).bits = true :: List.replicate (padding (n+1)) false := by
  have zero (w) : low w 0 = List.replicate w false := by
    induction w with
    | zero => rfl
    | succ w ih => simp [low,ih,List.replicate_succ]
  have init : Valid ⟨⟨1,padding (n+1)+1⟩,[]⟩ := by
    change 1 < 2^(padding (n+1)+1)
    rw [Nat.pow_succ];have := Nat.two_pow_pos (padding (n+1));omega
  refine ⟨(drained init).1,?_⟩
  rw [start,(drained init).2.1,bits,unpack_nil,List.append_nil]
  change low (padding (n+1)+1) 1 = _
  rw [low];simp [zero]

theorem size (s : Descending) : s.bits.length = s.rest.size + 8*s.output.length := by
  simp [bits,Reservoir.bits]

theorem complete {s : Descending} {data : Bits} (ready : s.Ready)
    (exact : s.bits = data.reverse ++ (start data.length).bits) :
    s.rest.size = 0 ∧ s.output = Zstd.Reverse.finish data := by
  have same : s.bits = align (data.reverse ++ [true]) := by
    rw [exact,(initial _).2]
    simp [align]
  have enough := aligned (data.reverse ++ [true])
  rw [← same,size] at enough
  have none : s.rest.size = 0 := by have := ready.2;omega
  refine ⟨none,unpack_injective ?_⟩
  rw [Zstd.Reverse.finish,unpack_pack,← same,bits,Reservoir.bits,none]
  rfl

/-- No term beyond the three low length bits affects the startup state. -/
theorem phase {a b : Nat} (eq : a%8 = b%8) : start a = start b := by
  have same : padding (a+1) = padding (b+1) := by
    unfold padding
    rw [Nat.add_mod,eq,← Nat.add_mod]
  rw [start,start,same]

theorem phase_iff {a b : Nat} : start a = start b ↔ a%8 = b%8 := by
  refine ⟨fun h => ?_,phase⟩
  have m := (initial a).2
  rw [h,(initial b).2] at m
  have count := congrArg List.length m
  simp only [List.length_cons,List.length_replicate,padding] at count
  omega

/-- Any sink which only prepends the reversed useful bits
    must have exactly this trailer before the first symbol. -/
theorem forced {initialBits data : Bits}
    (right : data.reverse ++ initialBits = unpack (Zstd.Reverse.finish data)) :
    initialBits = (start data.length).bits := by
  rw [Zstd.Reverse.finish,unpack_pack,align,List.length_append,List.length_reverse,
    List.length_singleton,List.append_assoc] at right
  rw [(initial _).2]
  exact List.append_cancel_left right

end RCompress.Wire.Descending
