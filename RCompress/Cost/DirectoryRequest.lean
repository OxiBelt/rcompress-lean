import RCompress.Formats.Container.IndexLayout

namespace RCompress.Container.Access

def cost (promised : Bool) (a : Array UInt8) (ptr : Nat) :=
  1 + (Footer.peek a (if promised then 27 else 28)).length +
  (if ptr = 0 then 0 else
    (slice a ptr 9).length + (slice a ptr ((request a ptr).getD 0)).length)

theorem control (p : Bool) (a : Array UInt8) :
    cost p a 0 ≤ if p then 28 else 29 := by
  have := Footer.cap a (if p then 27 else 28)
  rw [cost,ite_eq_left rfl];split <;> simp_all <;> omega

theorem read_bill {a : Array UInt8} {ptr : Nat} {c : Chunk} {pre wire tail : Bytes}
    (ok : Chunk.Word c wire) (file : a.toList = pre++wire++tail)
    (pos : ptr = pre.length) (positive : ptr ≠ 0) (p : Bool) :
    cost p a ptr ≤ (if p then 37 else 38)+wire.length ∧
    wire.length ≤ cost p a ptr := by
  have := Footer.cap a (if p then 27 else 28)
  have full : slice a ptr c.size = wire := by
    rw [slice_eq,file,pos,List.append_assoc,List.drop_left,← ok.length,List.take_left]
  have len : (slice a ptr 9).length ≤ 9 := by rw [slice_eq,List.length_take];omega
  rw [cost,ite_eq_right positive,requested ok file pos,Option.getD_some,full]
  cases p <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem charged {a : Array UInt8} {fr : Frame} {ptr : Nat} (wire : fr.WireWord a.toList)
    (valid : DirectoryAt fr.entries ptr) (present : ptr ≠ 0) (promised : Bool) :
    ∃ pre data tail c, a.toList = pre++data++tail ∧ pre.length = ptr ∧
      Chunk.Word c data ∧ c.value = .directory (expected fr.entries) ∧
      cost promised a ptr ≤ (if promised then 37 else 38)+data.length ∧
      data.length ≤ cost promised a ptr := by
  cases valid with
  | none => contradiction
  | one proof =>
    obtain ⟨e,mem,hit⟩ := List.mem_filterMap.mp
      (show (ptr,expected fr.entries) ∈ fr.entries.filterMap Located.directory by simp [proof])
    obtain ⟨_,_,_,word,file,pos⟩ := wire.spans mem
    rw [Located.directory] at hit
    split at hit
    next dir kind =>
      obtain ⟨off,eq⟩ := Prod.mk.inj (Option.some.inj hit)
      rw [off] at pos
      exact ⟨_,_,_,_,file,pos.symm,word,by rw [kind,eq],read_bill word file pos present promised⟩
    next => contradiction

end RCompress.Container.Access
