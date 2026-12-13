import RCompress.Cost.BookLayouts

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode Numerals Forward

def distinct (ls : List Nat) :=
  let n := deep ls 1
  n + if n < ls.length then 1 else 0

def bits (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem fits_iff (n w : Nat) : bits n ≤ w ↔ n ≤ 2^w := by
  rw [bits]
  split
  · have := Nat.two_pow_pos w;omega
  next more =>
    have eq := Nat.log2_lt (k := w) (show n-1 ≠ 0 by omega)
    omega

variable {ls : List Nat} {i : Nat} {b : Book}

theorem active_size (ls : List Nat) :
    ((List.range ls.length).filter (fun i => 1 ≤ width ls i)).length = deep ls 1 := by
  have all : (List.range ls.length).map (width ls) = ls := by
    apply List.ext_getElem
    · simp
    · intro j _ h
      simp [width,h]
  unfold deep
  conv => rhs;arg 2;rw [← all]
  rw [List.countP_map,List.countP_eq_length_filter]
  rfl

theorem fitsID (inside : i < ls.length) : idOf ls i < distinct ls := by
  have upper := (interval inside).2
  have all : deep ls 1 ≤ ls.length := List.countP_le_length
  rw [idOf,distinct]
  by_cases empty : width ls i = 0
  · have less : deep ls 1 < ls.length := by
      have le := (interval inside).1
      rw [empty] at le
      exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le upper List.countP_le_length)
    simp [empty,less]
  · have le := decreasing ls (show 1 ≤ width ls i by omega)
    rw [ite_eq_right empty];omega

theorem maxBits (ok : Rich b) : bits (distinct b.widths) ≤ 8 := by
  apply (fits_iff ..).mpr
  have := ok.1.2.1
  have : deep b.widths 1 ≤ b.widths.length := List.countP_le_length
  simp only [distinct];split <;> omega

theorem minimumFor {w : Nat} (b : Book) (put : Nat → BitVec w) (read : BitVec w → Reservoir)
    (ok : ∀ i < b.widths.length, read (put i) = lookup (table b) i) :
    bits (distinct b.widths) ≤ w := by
  let active := (List.range b.widths.length).filter (fun i => 1 ≤ width b.widths i)
  have len : active.length = deep b.widths 1 := active_size _
  let f := fun i => (put i).toNat
  have facts {x} (hit : x ∈ active) : x < b.widths.length ∧ 0 < width b.widths x :=
    ⟨List.mem_range.mp (List.mem_filter.mp hit).1,of_decide_eq_true (List.mem_filter.mp hit).2⟩
  have recover {x y} (left : x < b.widths.length) (right : y < b.widths.length)
      (same : f x = f y) : lookup (table b) x = lookup (table b) y := by
    rw [← ok _ left,← ok _ right,show put x = put y from BitVec.eq_of_toNat_eq same]
  have separate : (active.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (List.pairwise_lt_range.filter _).imp_of_mem
    intro i j a c lt eq
    obtain ⟨x,u⟩ := facts a
    obtain ⟨y,v⟩ := facts c
    have code := recover x y eq
    rw [info i u,info j v] at code
    obtain ⟨number,size⟩ := Reservoir.mk.inj code
    have h := width_spec u
    rw [size] at h number
    exact Nat.ne_of_lt lt (h.rank_unique (width_spec v) number)
  have subset : active.map f ⊆ List.range (2^w) := by
    intro y m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (put x).isLt
  rw [fits_iff,distinct,← len]
  split
  next vacant =>
    have short : active.length < (List.range b.widths.length).length := by simpa
    obtain ⟨i,here,bad⟩ := List.length_filter_lt_length_iff_exists.mp short
    have zero : width b.widths i = 0 := by simp at bad;omega
    have unique : (f i :: active.map f).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,separate⟩
      intro m
      obtain ⟨j,hit,eq⟩ := List.mem_map.mp m
      obtain ⟨idx,pos⟩ := facts hit
      have code := recover idx (List.mem_range.mp here) eq
      rw [info j pos,absent b zero] at code
      exact Nat.ne_of_gt pos (Reservoir.mk.inj code).2
    have fits : f i :: active.map f ⊆ List.range (2^w) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact List.mem_range.mpr (put i).isLt
      · exact subset m
    simpa using unique.length_le_of_subset fits
  next => simpa using separate.length_le_of_subset subset

end RCompress.Zstd.Huffman.Fields
