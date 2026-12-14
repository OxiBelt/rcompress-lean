import RCompress.Cost.LiteralAlias

namespace RCompress.Zstd.Literals.Short
open Wire Huffman

/-- Split at the sequence section without accessing the entropy state. -/
def divide (xs : Bytes) : Option (Header × Bytes × Bytes) := do
  let (h,content) ← readHeader xs
  let (a,r) ← cut h.packed content
  return (h,a,r)

variable {xs a r : Bytes} {h : Header} {k : Nat} {old book : Option Book}

theorem divide_iff :
    divide xs = some (h,a,r) ↔ a.length = h.packed ∧
      ∃ hdr, HeaderSpec h hdr ∧ xs = hdr++a++r := by
  simp only [divide,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,header_iff,
    cut_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨_,ok,rfl⟩,_,_,⟨len,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨len,_,ok,(List.append_assoc ..).symm⟩
  · rintro ⟨len,_,ok,rfl⟩
    exact ⟨_,_,⟨_,ok,List.append_assoc ..⟩,_,_,⟨len,rfl⟩,rfl,rfl,rfl⟩

theorem replace (found : divide xs = some (h,a,r)) (s : Bytes) :
    divide (choose h++a++s) = some (h,a,s) := by
  obtain ⟨len,_,ok,_⟩ := divide_iff.mp found
  exact divide_iff.mpr ⟨len,_,(least ok).1,rfl⟩

theorem transfer (found : divide xs = some (h,a,r)) (k : Nat) (old : Option Book) :
    read old k xs = if h.size ≤ k then
        (decode old h a).map (fun (out,b) => (out,b,r))
      else none := by
  obtain ⟨len,hdr,ok,rfl⟩ := divide_iff.mp found
  have head := (header_iff (xs := hdr++(a++r)) (tail := a++r)).mpr ⟨_,ok,rfl⟩
  have data := (cut_iff (bs := a++r) (tail := r)).mpr ⟨len,rfl⟩
  rw [read,List.append_assoc,head]
  simp only [Option.bind_eq_bind,Option.bind_some]
  split
  · simp only [data,Option.bind_some]
    cases decode old h a <;> rfl
  · rfl

theorem miss (bad : divide xs = none) (k : Nat) (old : Option Book) : read old k xs = none := by
  cases hit : read old k xs with
  | none => rfl
  | some result =>
    obtain ⟨out,b,tail⟩ := result
    obtain ⟨_,_,complete,rfl⟩ := exact_read.mp hit
    cases complete with
    | @block h head body _ _ hdr len data =>
      have pos := (divide_iff (xs := head++body++tail) (r := tail)).mpr ⟨len,_,hdr,rfl⟩
      rw [bad] at pos
      contradiction

end RCompress.Zstd.Literals.Short
