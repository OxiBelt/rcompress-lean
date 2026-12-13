import RCompress.Formats.Zstd.Huffman.FieldOrdinal

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode Numerals Forward

/-- Byte identifier within a particular book. All deeper words precede
    the current width. Equal widths retain symbol order, zeros come last. -/
def serial (ls : List Nat) (i : Nat) :=
  let w := width ls i
  deep ls (w+1)+(ls.take i).count w

structure Band where
  maxID : UInt8
  bias : UInt8
  deriving Repr, BEq

def band (ls : List Nat) (k : Nat) : Band :=
  ⟨UInt8.ofNat (deep ls k-1),UInt8.ofNat (deep ls (k+1) - base .longerFirst ls k)⟩

def Rich (b : Book) := Compact b ∧ b.depth ∈ b.widths

theorem enough {b : Book} {bs : Bytes} (ok : BookSpec b bs) : Rich b := by
  refine ⟨transmitted ok,?_⟩
  obtain ⟨_,_,pos,_,_,_,_,_,_,_,_,one,repr⟩ := ok
  rw [repr]
  exact List.mem_map.mpr ⟨1,one,by simp [asWidth]⟩

variable {b : Book} {i k j : Nat} {ls : List Nat}

theorem interval (inside : i < ls.length) :
    deep ls (width ls i+1) ≤ serial ls i ∧ serial ls i < deep ls (width ls i) := by
  have le := (List.take_sublist (i+1) ls).count_le (width ls i)
  rw [List.take_add_one,List.getElem?_eq_getElem inside] at le
  simp only [width,List.getElem?_eq_getElem inside,Option.getD_some] at le
  rw [List.count_append] at le
  simp at le
  rw [serial,partition ls (width ls i)]
  simp only [width,List.getElem?_eq_getElem inside,Option.getD_some]
  omega

theorem smallID (inside : i < ls.length) (size : ls.length ≤ 256) : serial ls i < 256 :=
  Nat.lt_of_lt_of_le (interval inside).2 (Nat.le_trans List.countP_le_length size)

theorem decreasing (ls : List Nat) (le : k ≤ j) : deep ls j ≤ deep ls k := by
  induction j with
  | zero => rw [show k = 0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases same : j+1 = k
    · rw [same];exact Nat.le_refl _
    specialize ih (by omega)
    rw [partition] at ih
    omega

theorem maxID (ok : Rich b) (le : k ≤ b.depth) :
    (band b.widths k).maxID.toNat+1 = deep b.widths k := by
  have pos : 0 < deep b.widths k :=
    List.countP_pos_iff.mpr ⟨_,ok.2,decide_eq_true le⟩
  have cap : deep b.widths k ≤ 256 := Nat.le_trans List.countP_le_length ok.1.2.1
  rw [band,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega),Nat.sub_add_cancel pos]

theorem recover (ok : Rich b) (inside : i < b.widths.length)
    (live : 0 < width b.widths i) :
    serial b.widths i - (band b.widths (width b.widths i)).bias.toNat =
    numeral .longerFirst b.widths i (width b.widths i) := by
  have slot := (interval inside).1
  have small := smallID inside ok.1.2.1
  have upper := population b.ok ok.1.2.2 ((width_spec live).depth_le b.ok)
  rw [band,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega),serial,numeral];omega

end RCompress.Zstd.Huffman.Fields
