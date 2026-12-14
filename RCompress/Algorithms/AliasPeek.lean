import RCompress.Cost.LiteralUnique
import RCompress.Formats.Zstd.LiteralCut

namespace RCompress.Zstd.Literals.Short

/-- Parse a complete header from an already bounded sample. -/
def note (pre : Bytes) : Option (Header × Nat) := do
  let (h,r) ← readHeader pre
  return (h,pre.length-r.length)

variable {h : Header} {xs front a rest : Bytes} {d : Nat}

theorem note_iff :
    note (xs.take 5) = some (h,d) ↔
      ∃ front tail, HeaderSpec h front ∧ front.length = d ∧ xs = front++tail := by
  constructor
  · intro got
    obtain ⟨⟨_,r⟩,hdr,eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    obtain ⟨pre,ok,len⟩ := header_iff.mp hdr
    refine ⟨pre,r++xs.drop 5,ok,by rw [len,List.length_append,Nat.add_sub_cancel],?_⟩
    rw [← List.append_assoc,← len,List.take_append_drop]
  · rintro ⟨pre,tail,ok,rfl,rfl⟩
    have space := ok.bound.2.2
    rw [Wire.unpack_length] at space
    have endEq := (header_iff (xs := pre++tail.take (5-pre.length))).mpr ⟨_,ok,rfl⟩
    rw [note,List.take_append,List.take_of_length_le (by omega : pre.length ≤ 5),endEq]
    simp

theorem absent (none : divide xs = Option.none) (seen : note (xs.take 5) = some (h,d)) :
    xs.length < d+h.packed := by
  obtain ⟨pre,tail,ok,rfl,rfl⟩ := note_iff.mp seen
  rw [List.length_append]
  apply Nat.lt_of_not_ge
  intro ge
  have space : (tail.take h.packed).length = h.packed := List.length_take_of_le (by omega)
  have eq := (divide_iff (xs := pre++tail) (r := tail.drop h.packed)).mpr
    ⟨space,pre,ok,by rw [List.append_assoc,List.take_append_drop]⟩
  rw [none] at eq
  contradiction

theorem located (ok : HeaderSpec h front) (a rest : Bytes) :
    note ((front++a++rest).take 5) = some (h,front.length) :=
  note_iff.mpr ⟨_,_,ok,rfl,List.append_assoc ..⟩

end RCompress.Zstd.Literals.Short
