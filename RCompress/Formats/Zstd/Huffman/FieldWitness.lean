import RCompress.Formats.Zstd.Huffman.FieldRange

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode Numerals Forward

def witness (k : Nat) :=
  List.replicate (limit k) k ++
    if k = 9 then [1,8] else if k = 10 then [1,2,8]
    else if k = 11 then [1,2,3,9] else []

def good (k : Nat) :=
  Fits (witness k) k ∧ used (witness k) k = 2^k ∧
  (witness k).length ≤ 256 ∧ 0 < width (witness k) ((witness k).length-1)

instance (k : Nat) : Decidable (good k) := by unfold good;infer_instance

set_option maxRecDepth 4096 in
theorem possible (k : Nat) (positive : 0 < k) (bound : k ≤ 11) : good k := by
  have all : ∀ i : Fin 11, good (i.val+1) := by decide +kernel
  have hit := all ⟨k-1,by omega⟩
  dsimp only at hit
  rw [Nat.sub_add_cancel positive] at hit
  exact hit

theorem sent (b : Book) (ok : Compact b) (peak : b.depth ∈ b.widths)
    (last : 0 < width b.widths (b.widths.length-1)) : ∃ desc, BookSpec b desc := by
  have complete := Training.express ok.2.2 peak b.ok.2 ok.1 ok.2.1 last
  exact ⟨_,_,(Dyadic.send_spec complete).1,complete⟩

theorem zero : Reachable ⟨0,0⟩ := by
  let b : Book := ⟨[0,1,1],1,by decide⟩
  refine ⟨b,sent b (by unfold Compact b;decide) (by decide) (by decide),0,by decide,?_⟩
  decide +kernel

theorem active {k i : Nat} (pos : 0 < k) (le : k ≤ 11) (inside : i < limit k) :
    Reachable ⟨i,k⟩ := by
  obtain ⟨fit,full,size,last⟩ := possible k pos le
  let b : Book := ⟨witness k,k,fit⟩
  have lt : i < (List.replicate (limit k) k).length := by simpa
  have hit : (witness k)[i]? = some k := by
    rw [witness,List.getElem?_append_left lt,List.getElem?_replicate_of_lt inside]
  have w : width b.widths i = k := by
    change width (witness k) i = _
    rw [width,hit];rfl
  have allowed := sent b ⟨le,size,full⟩ (List.mem_of_getElem? hit) last
  have present : 0 < width b.widths i := by omega
  refine ⟨b,allowed,i,width_pos present,?_⟩
  rw [info i present,w,numeral]
  change Reservoir.mk (base .longerFirst (witness k) k + ((witness k).take i).count k) k = _
  have start : base .longerFirst (witness k) k = 0 := by simp [base,full]
  rw [start,witness,List.take_append_of_le_length (Nat.le_of_lt lt),
    List.take_replicate,Nat.min_eq_left (Nat.le_of_lt inside),List.count_replicate]
  simp

theorem exact (r : Reservoir) : Reachable r ↔ FitsSlot r := by
  constructor
  · rintro ⟨b,⟨_,desc⟩,i,_,rfl⟩
    exact threshold (transmitted desc) i
  · obtain ⟨v,k⟩ := r
    intro h
    change v < limit k at h
    by_cases e : k = 0
    · subst k
      change v < 1 at h
      rw [show v = 0 by omega];exact zero
    by_cases cap : k ≤ 11
    · exact active (by omega) cap h
    · simp [limit,cap,show ¬k ≤ 8 by omega,show k ≠ 9 by omega] at h

end RCompress.Zstd.Huffman.Fields
