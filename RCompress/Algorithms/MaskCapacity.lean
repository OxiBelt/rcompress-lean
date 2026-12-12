import RCompress.Algorithms.RepeatMask

namespace RCompress.Container.Repeats

/-- A legal leading-field witness for each membership query. -/
def witness (i : Nat) : MetaField :=
  if i < 676 then ⟨UInt8.ofNat (65+i/26),UInt8.ofNat (65+i%26),[]⟩
  else if i = 676 then ⟨105,100,[]⟩ else MetaField.mtime 0

theorem witnesses {i : Nat} (h : i < 678) :
    (witness i).Valid .before ∧ slot (witness i).code = i := by
  rw [witness]
  split
  next small =>
    have a : (UInt8.ofNat (65+i/26)).toNat = 65+i/26 := by
      rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    have b : (UInt8.ofNat (65+i%26)).toNat = 65+i%26 := by
      rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    have x : MetaField.upper (UInt8.ofNat (65+i/26)) := by
      rw [MetaField.upper,a];omega
    have y : MetaField.upper (UInt8.ofNat (65+i%26)) := by
      rw [MetaField.upper,b];omega
    refine ⟨⟨by simp,.inl ⟨x,y⟩⟩,?_⟩
    rw [MetaField.code]
    simp only [slot,a,b]
    have test : 65 ≤ 65+i/26 ∧ 65+i/26 ≤ 90 ∧ 65 ≤ 65+i%26 ∧ 65+i%26 ≤ 90 := by omega
    simp only [test,true_and,↓reduceIte]
    omega
  next large =>
    split
    next same =>
      subst i
      exact ⟨⟨by simp,.inr ⟨rfl,.inl ⟨rfl,ByteArray.isValidUTF8_empty⟩⟩⟩,rfl⟩
    next ne =>
      have eq : i = 677 := by omega
      subst i
      exact ⟨(MetaField.time_roundtrip (by decide : -(2^63 : Int) ≤ 0) (by decide)).1,rfl⟩

/-- A policy code must distinguish any two masks if, without access
    to the original records, it answers every legal field query. -/
def Sufficient (bits : Nat) (encode : Nat → Nat) (query : Nat → Label → Bool) :=
  ∀ m < 2^678, encode m < 2^bits ∧
    ∀ f : MetaField, f.Valid .before → query (encode m) f.code = m.testBit (slot f.code)

theorem minimum {bits : Nat} {encode : Nat → Nat} {query : Nat → Label → Bool}
    (ok : Sufficient bits encode query) : 678 ≤ bits := by
  let recover (s i : Nat) := if i < 678 then query s (witness i).code else false
  have recover_eq (m : Nat) (small : m < 2^678) : recover (encode m) = m.testBit := by
    funext i
    unfold recover
    split
    next fit =>
      obtain ⟨legal,eq⟩ := witnesses fit
      rw [(ok m small).2 _ legal,eq]
    next above =>
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt above)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small le)).symm
  have distinct : ((List.range (2^678)).map Nat.testBit).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro a b ne eq
    exact ne (Nat.eq_of_testBit_eq (congrFun eq))
  have sub : (List.range (2^678)).map Nat.testBit ⊆ (List.range (2^bits)).map recover := by
    intro points h
    obtain ⟨m,member,rfl⟩ := List.mem_map.mp h
    have lt := List.mem_range.mp member
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (ok m lt).1,recover_eq m lt⟩
  have le := distinct.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at le
  exact Nat.le_of_not_gt (fun h => Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h) le)

def allLabels := (List.range 678).map witness

theorem legal_allLabels (f : MetaField) (mem : f ∈ allLabels) : f.Valid .before := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
  exact (witnesses (List.mem_range.mp h)).1

theorem unique_labels : (allLabels.map MetaField.code).Nodup := by
  rw [allLabels,List.map_map,List.Nodup,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b left right ne eq
  have same := congrArg slot eq
  dsimp only [Function.comp] at same
  rw [(witnesses (List.mem_range.mp left)).2,(witnesses (List.mem_range.mp right)).2] at same
  exact ne same

def keepBits (m : Nat) (f : MetaField) := m.testBit (slot f.code)
def exampleFields (m : Nat) := allLabels.filter (keepBits m)

theorem example_valid (m : Nat) : Metadata.Valid .before (exampleFields m) := by
  have distinct : ((exampleFields m).map MetaField.code).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.filter _ (List.pairwise_map.mp unique_labels)
  have once (tag : Label) :
      (exampleFields m).countP (fun f => f.code == tag) ≤ 1 := by
    have h := distinct.count (a := tag)
    rw [List.count_eq_countP,List.countP_map] at h
    exact Nat.le_trans (Nat.le_of_eq h) (by split <;> decide)
  exact ⟨fun f h => legal_allLabels f (List.mem_filter.mp h).1, once _,once _⟩

theorem filtered_label (m : Nat) {fs : List MetaField} {g : MetaField} (inside : g ∈ fs) :
    selected [⟨false,fs.filter (keepBits m)⟩] g.code = m.testBit (slot g.code) := by
  apply Bool.eq_iff_iff.mpr
  rw [selected_iff]
  constructor
  · rintro ⟨a,mem,f,hit,eq⟩
    rw [List.mem_singleton.mp mem] at hit
    have selected : keepBits m f = true := (List.mem_filter.mp hit).2
    rwa [keepBits,eq] at selected
  · intro bit
    exact ⟨_,List.mem_singleton_self _,g,List.mem_filter.mpr ⟨inside,bit⟩,rfl⟩

theorem realizes (m : Nat) {i : Nat} (lt : i < 678) :
    selected [⟨false,exampleFields m⟩] (witness i).code = m.testBit i := by
  have mem : witness i ∈ allLabels := List.mem_map.mpr ⟨_,List.mem_range.mpr lt,rfl⟩
  have h := filtered_label m mem
  rw [(witnesses lt).2] at h
  exact h

end RCompress.Container.Repeats
