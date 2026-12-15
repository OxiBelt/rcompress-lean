import RCompress.Formats.Deflate.SurplusReplay

namespace RCompress.Deflate.Surplus
open LZ Wire RCompress.Deflate.Dynamic

variable {k : Nat} {b : Books} {head data : Bits}

theorem exact_modes (pos : 0 < k) (merged : Bool) :
    (Variant.Learn.data merged (symbols k false)).length = bodyBits k merged := by
  rw [Variant.Learn.data,Variant.Learn.measure,Variant.Learn.book]
  cases merged with
  | false => rw [Variant.Learn.identity];exact trainer pos false
  | true => rw [proxy];exact trainer pos true

theorem decision (pos : 0 < k) :
    Variant.Learn.mode (symbols k false) = true ↔ 3 ≤ k := by
  simp only [Variant.Learn.mode,decide_eq_true_eq,exact_modes pos,bodyBits,Bool.false_eq_true,
    ↓reduceIte]
  omega

theorem saving (large : 3 ≤ k) :
    (Variant.Learn.solve (symbols k false)).length + 2*k =
      (Variant.Learn.data false (symbols k false)).length + 5 := by
  have pos : 0 < k := by omega
  rw [Variant.Learn.solve,(decision pos).mpr large,exact_modes pos,exact_modes pos]
  simp [bodyBits];omega

theorem wire (large : 629 ≤ k) (h : HeaderSpec .complete b head)
    (strict : BodySpec b.ll b.dd (symbols k false) data) :
    (Variant.Dual.encode (symbols k false)).length + (2*k-1257)/8 ≤
      (pack (Variant.Dual.close head data)).length := by
  have pos : 0 < k := by omega
  have le := lower pos (body_encoding.mp strict).1
  rw [← (body_encoding.mp strict).2] at le
  have minHead := h.complete_minimum.1
  have alt := Variant.Dual.best (Variant.Dual.fee (symbols k false) true)
    (Variant.Learn.safe (available pos false) true)
  have high : (Variant.Dual.code (Variant.Learn.book true (symbols k false))).length ≤ 1335 :=
    Variant.Dual.trained_ceiling _
  rw [Variant.Dual.size (available pos false),Variant.Dual.bytes,pack_length,pack_length]
  rw [Variant.Dual.close,List.length_cons,List.length_cons,List.length_cons,List.length_append,
    exact_modes pos] at alt
  simp only [Variant.Dual.close,List.length_cons,List.length_append,bodyBits,
    Bool.false_eq_true,↓reduceIte] at le alt ⊢
  omega

def Strict (ts : List Token) (raw : Bytes) :=
  ∃ (b : Books) (head bits : Bits), HeaderSpec .complete b head ∧ BodySpec b.ll b.dd ts bits ∧
    raw = pack (Variant.Dual.close head bits)

theorem grows (budget : Nat) :
    ∃ (ts : List Token) (out : Bytes), Expands limits [] ts out ∧ Variant.count258 ts = 1 ∧
      (∃ raw, Strict ts raw) ∧
      Variant.File .complete 32768 [] out (Variant.Dual.encode ts) ∧
      ∀ raw, Strict ts raw → (Variant.Dual.encode ts).length + budget < raw.length := by
  let k := 4*budget+633
  have large : 629 ≤ k := by unfold k;omega
  have pos : 0 < k := by omega
  obtain ⟨out,path,_⟩ := realized pos
  refine ⟨_,out,path,one _,?_,Variant.Dual.file path,?_⟩
  · exact ⟨_,_,_,_,Training.header_ok (symbols k false),Variant.Dual.strict_ready (fixed_ready path),rfl⟩
  · rintro _ ⟨_,_,_,header,valid,rfl⟩
    have h := wire large header valid
    have more : budget < (2*k-1257)/8 := by unfold k;omega
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left more _) h

end RCompress.Deflate.Surplus
