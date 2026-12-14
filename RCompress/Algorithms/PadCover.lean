import RCompress.Algorithms.PadAccept

namespace RCompress.Deflate.Splice.Pad
open Wire Align

variable {p cap : Nat} {h : Bits} {m : Method} {a : Piece} {xs : List Piece}

theorem opening (ok : Parts .complete (a::xs) []) :
    Spells .complete a [] ∧ Parts .complete xs [] := by
  generalize e : ([] : List LZ.Token) = ts at ok
  cases ok with
  | cons x y =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
    exact ⟨x,y⟩

theorem alternative (pos : h.length = padding p) (nonzero : p%8 ≠ 0)
    (valid : Fits p cap h (a::xs)) :
    ∃ m ∈ candidates p cap h, charge p m ≤ (encode p (a::xs)).length := by
  obtain ⟨parts,n,aligned,matchEq⟩ := valid
  obtain ⟨first,rest⟩ := opening parts
  rw [List.length_cons] at n
  have left : cap ≠ 0 := by omega
  have opts : options p cap = [Method.raw,.tree] ++
      (Align.select (p+10) (cap-1)).toList.map Method.fixed := by
    rw [options,ite_eq_right nonzero,ite_eq_right left]
  have small : h.length < 8 := by rw [pos];exact Nat.mod_lt _ (by decide)
  generalize e : ([] : List LZ.Token) = ts at first
  cases first with
  | stored gap data le =>
    have bits := needs (a := false) (b := false) (by rfl) matchEq
    refine ⟨.raw,List.mem_filter.mpr ⟨by simp [opts],beq_iff_eq.mpr bits⟩,?_⟩
    rw [charge,encode,List.length_append,Piece.size,Piece.span]
    omega
  | fixed bodyOk =>
    rw [← e] at bodyOk
    obtain ⟨_,rfl⟩ := body_encoding.mp bodyOk
    change matchBits h (before p (ten::xs)) at matchEq
    rw [matchBits,fixedPrefix _ _ small] at matchEq
    change (endAt p (ten::xs))%8 = 0 at aligned
    rw [cons,ten_size] at aligned
    obtain ⟨next,hit,le⟩ := capped rest (by omega : xs.length ≤ cap-1) aligned
    refine ⟨.fixed next,List.mem_filter.mpr ⟨by simp [opts,hit],beq_iff_eq.mpr matchEq.symm⟩,?_⟩
    change charge p (.fixed next) ≤ (encode p (ten::xs)).length
    rw [charge,encode,List.length_append,Piece.size,ten_size]
    unfold endAt at le ⊢;omega
  | dynamic decl bodyOk =>
    have tag := needs (a := false) (b := true) (by rfl) matchEq
    rw [← e] at bodyOk
    have path := Parts.cons (Spells.dynamic decl bodyOk) rest
    exact ⟨.tree,List.mem_filter.mpr ⟨by simp [opts],beq_iff_eq.mpr tag⟩,by
      simpa only [charge,Filler.price,Filler.choose] using
        Filler.minimum (hint h) path aligned⟩

theorem cover (pos : h.length = padding p) (valid : Fits p cap h xs) :
    ∃ m ∈ candidates p cap h, charge p m ≤ (encode p xs).length := by
  by_cases z : p%8 = 0
  · have clear : h = [] := List.length_eq_zero_iff.mp (by rw [pos,padding,z])
    exact ⟨.plain,by simp [candidates,clear,options,z,allows],Nat.zero_le _⟩
  cases xs with
  | nil => exact False.elim (z valid.aligned)
  | cons => exact alternative pos z valid

end RCompress.Deflate.Splice.Pad
