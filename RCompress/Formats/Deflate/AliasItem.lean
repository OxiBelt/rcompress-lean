import RCompress.Formats.Deflate.AliasBand

namespace RCompress.Deflate.Variant
open Wire LZ

inductive Event (ll dd : Alphabet) : Item → Bits → Prop where
  | normal {i bs} : ItemSpec ll dd i bs → Event ll dd i bs
  | alternate {d j a b c e} :
    ll.shape 284 a → Field 5 31 b → dd.shape j c → Band.Extra offsets j d e →
    Event ll dd (some (.copy d 258)) (a++b++c++e)

variable {ll dd : Alphabet} {i : Item} {d n : Nat} {bs : Bits}

theorem bundled :
    Event ll dd (some (.copy d n)) bs ↔
      ∃ idx j a b c e, ll.shape (257+idx) a ∧ Length idx n b ∧
        dd.shape j c ∧ Band.Extra offsets j d e ∧ bs = a++b++c++e := by
  constructor
  · intro ok
    cases ok with
    | normal spec =>
      cases spec with
      | copy left value next right => exact ⟨_,_,_,_,_,_,left,Or.inl value,next,right,rfl⟩
    | alternate left value next right =>
      exact ⟨27,_,_,_,_,_,left,Or.inr ⟨rfl,rfl,value⟩,next,right,rfl⟩
  · rintro ⟨idx,j,a,b,c,e,left,(value|⟨rfl,rfl,x⟩),right,tail,rfl⟩
    · exact .normal (.copy left value right tail)
    · exact .alternate left x right tail

def canUse (ll dd : Alphabet) (d : Nat) :=
  1 ≤ d ∧ d ≤ 32768 ∧ ll.active 284 ∧ dd.active (Band.find d offsets)

def other (ll dd : Alphabet) (d : Nat) :=
  ll.word 284 ++ low 5 31 ++ dd.word (Band.find d offsets) ++ Band.tailBits offsets d

theorem encoding :
    Event ll dd i bs ↔ (permitted ll dd i ∧ bs = emit ll dd i) ∨
      ∃ d, i = some (.copy d 258) ∧ canUse ll dd d ∧ bs = other ll dd d := by
  constructor
  · intro ok
    cases ok with
    | normal item => exact Or.inl (item_encoding.mp item)
    | alternate left len right extra =>
      obtain ⟨l,rfl⟩ := ll.encoding.mp left
      obtain ⟨_,rfl⟩ := field_iff.mp len
      obtain ⟨lo,hi,rfl,rfl⟩ := (Band.extra_iff distances_valid).mp extra
      obtain ⟨r,rfl⟩ := dd.encoding.mp right
      exact Or.inr ⟨_,rfl,⟨lo,by omega,l,r⟩,rfl⟩
  · rintro (ok|⟨d,rfl,⟨lo,hi,left,right⟩,rfl⟩)
    · exact .normal (item_encoding.mpr ok)
    · exact .alternate (ll.encoding.mpr ⟨left,rfl⟩) (field_iff.mpr ⟨by decide,rfl⟩)
        (dd.encoding.mpr ⟨right,rfl⟩) ((Band.extra_iff distances_valid).mpr ⟨lo,by omega,rfl,rfl⟩)

theorem positive (ok : Event ll dd i bs) : 0 < bs.length := by
  rcases encoding.mp ok with ⟨permit,rfl⟩|⟨_,_,_,rfl⟩
  · exact emit_pos permit
  · simp only [other,List.length_append,low_length];omega

end RCompress.Deflate.Variant
