import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def Inside (a : Origin) (x : UInt8) := a.val ≤ x.toNat ∧ x.toNat < a.val+16
instance (a : Origin) (x : UInt8) : Decidable (Inside a x) := by unfold Inside;infer_instance

def Valid (a : Origin) (xs : Bytes) := ∀ x ∈ xs, Inside a x
def offset (a : Origin) (x : UInt8) := x.toNat-a.val
def restore (a : Origin) (d : Nat) := UInt8.ofNat (a.val+d)

variable {a : Origin} {x : UInt8} {xs : Bytes}

theorem shift (h : Inside a x) : offset a x < 16 ∧ restore a (offset a x) = x := by
  unfold Inside at h
  unfold offset restore
  rw [Nat.add_sub_of_le h.1,UInt8.ofNat_toNat]
  exact ⟨by omega,rfl⟩

theorem inverse {d : Nat} (hi : d < 16) :
    Inside a (restore a d) ∧ offset a (restore a d) = d := by
  unfold Inside restore offset
  rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  omega

theorem sizeAt (a : Origin) (x : UInt8) :
    width (widths a) x.toNat = if Inside a x then 4 else 0 := by
  simp only [Inside,width,widths,List.getElem?_append,List.length_replicate,List.getElem?_replicate]
  repeat' first | rfl | omega | split

theorem support : Supported (book a).alphabet xs ↔ Valid a xs := by
  unfold Supported Valid
  have elem (b : UInt8) : (book a).alphabet.active b.toNat ↔ Inside a b := by
    change 0 < width (widths a) b.toNat ↔ _
    rw [sizeAt];split <;> simp [*]
  simp only [elem]

theorem ordinal (ok : Inside a x) :
    (book a).alphabet.word x.toNat = high 4 (offset a x) := by
  have full : used (widths a) 4 = 2^4 := (complete a).capacity.2.1
  change word .longerFirst (widths a) x.toNat = _
  simp only [word,sizeAt,ite_eq_left ok,numeral,base,full,Nat.sub_self,Nat.zero_add]
  have bound := (shift ok).1
  unfold offset at *
  simp only [widths,List.take_append,List.take_replicate,List.count_append,
    List.count_replicate,List.length_replicate]
  simp [Nat.min_eq_left (Nat.le_of_lt bound)]

theorem spelling (ok : Valid a xs) :
    spell (book a).alphabet xs = xs.flatMap (fun x => high 4 (offset a x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    change (book a).alphabet.word x.toNat ++ spell (book a).alphabet xs = _
    rw [ordinal head,ih tail,List.flatMap_cons]

end RCompress.Zstd.Huffman.Pairs
