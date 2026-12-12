import RCompress.Formats.Container.Chunk

/-!
A footer including a nonzero total size makes its own width depend
on its value. The least fixed point requires at most one correction.
The lower bound also covers redundant encodings of the size, pointer
and outer length.
-/
namespace RCompress.Container.SelfSize
open Wire

def width (n : Nat) := (Varint.put n).length

theorem fits (n : Nat) : 0 < width n ∧ n < 128^width n := (Varint.put_spec _).bounds

theorem mono {x y : Nat} (le : x ≤ y) : width x ≤ width y :=
  Varint.size_iff.mpr ⟨(fits y).1,Nat.lt_of_le_of_lt le (fits y).2⟩

theorem growth (k : Nat) : k+1 ≤ 128^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

/-- The base excludes only the size field itself. -/
def solve (base : Nat) :=
  let k := width base
  if base+k < 128^k then base+k else base+k+1

theorem fixed (base : Nat) : solve base = base + width (solve base) := by
  have start := fits base
  rw [solve]
  split
  next enough =>
    have upper : width (base+width base) ≤ width base :=
      Varint.size_iff.mpr ⟨start.1,enough⟩
    have lower := mono (Nat.le_add_right base (width base))
    omega
  next overflow =>
    have upper : width (base+width base+1) ≤ width base + 1 := by
      have := growth (width base)
      apply Varint.size_iff.mpr
      rw [Nat.pow_succ]
      omega
    have lower : ¬ width (base+width base+1) ≤ width base := by
      intro h
      have fit : base+width base+1 < 128^width base := (Varint.size_iff.mp h).2
      omega
    omega

theorem least {base y : Nat} (large : base+width y ≤ y) : solve base ≤ y := by
  have lower := mono (by omega : base ≤ y)
  rw [solve]
  split
  · omega
  next overflow =>
    by_cases h : width y ≤ width base
    · have fit : y < 128^width base := (Varint.size_iff.mp h).2
      omega
    · omega

theorem ambiguous : solve 126 = 127 ∧ 127 = 126 + width 127 ∧ 128 = 126 + width 128 ∧
    127 + width 127 ≠ solve 127 := by decide +kernel

def base (before ptr : Nat) := before + 2 + width ptr

def footer (before ptr : Nat) : Footer := ⟨solve (base before ptr),ptr⟩

theorem writable {before ptr : Nat} (size : solve (base before ptr) < 2^63) (ok : ptr < 2^63) :
    Chunk.Writable (.footer (footer before ptr)) := by
  have h : (footer before ptr).Valid := ⟨size,ok⟩
  have bound := (Footer.written h).valid
  exact ⟨h,by simp only [Piece.put,List.length_cons];omega⟩

theorem footer_length {f : Footer} (valid : f.Valid) :
    (Chunk.put (.footer f)).length = 2 + width f.size + width f.directory := by
  have bound := (Footer.written valid).valid
  have short : (Piece.footer f).put.length < 128 := by
    simp only [Piece.put,List.length_cons];omega
  rw [Chunk.put,blobBytes,List.length_append,Varint.put,ite_eq_left short]
  simp only [Piece.put,Footer.put,List.length_cons,List.length_append,List.length_reverse,
    List.length_nil,width]
  omega

theorem exact_total {before ptr : Nat} (size : solve (base before ptr) < 2^63) (ok : ptr < 2^63) :
    let f := footer before ptr
    before + (Chunk.put (.footer f)).length = f.size := by
  dsimp only
  rw [footer_length (show (footer before ptr).Valid from ⟨size,ok⟩)]
  have h := fixed (base before ptr)
  unfold footer
  dsimp only
  unfold base at *
  omega

theorem lower_bound {before ptr total : Nat} {xs : Bytes} {c : Chunk}
    (actual : c.value = .footer ⟨total,ptr⟩)
    (word : c.Word xs) (sized : total = before + xs.length) :
    (footer before ptr).size ≤ total := by
  obtain ⟨initial,_,piece,_,rfl⟩ := word
  rw [actual] at piece
  cases piece with
  | footer body =>
    obtain ⟨a,b,u,v,rfl⟩ := body
    have len := (Varint.bound initial).2.1
    have l : width total ≤ a.length := Varint.shortest u.1
    have r : width ptr ≤ b.length := Varint.shortest v.1
    apply least
    simp only [List.length_append,List.length_reverse,List.length_cons] at sized
    unfold base
    omega

end RCompress.Container.SelfSize
