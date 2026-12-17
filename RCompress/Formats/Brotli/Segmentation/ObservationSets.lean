import RCompress.Formats.Brotli.Segmentation.AllArrivals

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def signature (xs : Bytes) := (Joint.paired xs,masks xs)

theorem representative (op : Rewrite) (xs : Bytes) (q : Nat) :
    flags op q (xs.map fun b => byte (kind b)) = flags op q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,flags,flags,request_eq,ih]

theorem interiorEq {xs : Bytes} (len : xs.length = 4) :
    masks (sample (code xs)) = masks xs := by
  simp only [norm len,masks,sector,representative]

theorem exitEq {xs : Bytes} (len : xs.length = 4) :
    Joint.paired (sample (code xs)) = Joint.paired xs := by
  have h : ∀ x, Joint.tag (byte (kind x)) = Joint.tag x := fun x => (kinds x).2
  simp only [norm len,Joint.paired,List.map_map,Function.comp_def,h]

theorem semantic {xs ys : Bytes} (a : xs.length = 4) (b : ys.length = 4) :
    signature xs = signature ys ↔
    ∀ op, ∀ q < Segment.width op,
      ending op q xs = ending op q ys ∧ flags op q xs = flags op q ys := by
  rw [signature,signature,Prod.mk.injEq,Joint.distinguish]
  constructor
  · rintro ⟨endEq,mask⟩ op q h
    exact ⟨endEq op q h,by rw [← interior a op h,← interior b op h,mask]⟩
  · intro h
    have sectors (op : Rewrite) : sector op xs = sector op ys :=
      same fun q lo => congrArg row (h op q lo).2
    exact ⟨fun op q lo => (h op q lo).1,by rw [masks,masks,sectors,sectors]⟩

def samples := (List.range 625).map sample

def values {α : Type} [BEq α] (f : Bytes → α) := (samples.map f).eraseDups

def Canonical {α : Type} (f : Bytes → α) :=
  ∀ xs : Bytes, xs.length = 4 → f (sample (code xs)) = f xs

theorem paired : Canonical signature := by
  intro xs len
  rw [signature,signature,exitEq len,interiorEq len]

theorem attainable {α : Type} [BEq α] [LawfulBEq α] {f : Bytes → α}
    (ok : Canonical f) (a : α) : a ∈ values f ↔ ∃ xs : Bytes, xs.length = 4 ∧ f xs = a := by
  rw [values,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨xs,hit,e⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hit
    exact ⟨_,size _,e⟩
  · rintro ⟨xs,le,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr (small xs),rfl⟩,ok xs le⟩

theorem unique {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons,List.mem_eraseDups]
    exact ⟨by simp,unique _⟩
termination_by xs.length
decreasing_by rw [List.length_cons];exact Nat.lt_succ_of_le (List.length_filter_le ..)

end Tile

end RCompress.Brotli.Segment
