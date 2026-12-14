import RCompress.Formats.Container.IndexProbe
import RCompress.Cost.EntryWidth

namespace RCompress.Container.Access
open Wire ByteGrammar

def lengths : ByteGrammar (Nat × Nat) := do
  let ptr ← Varint.field
  let len ← Varint.field
  return (ptr,len)

theorem lead_iff {ptr len : Nat} {bs : Bytes} :
    lengths.accepts (ptr,len) bs ↔ ∃ a b, Varint.field.accepts ptr a ∧
      Varint.field.accepts len b ∧ bs = a++b := by
  constructor
  · rintro ⟨_,_,_,ok,rest,rfl⟩
    obtain ⟨_,hit,eq⟩ := bind_pure.mp rest
    cases eq;exact ⟨_,_,ok,hit,rfl⟩
  · rintro ⟨_,_,ok,hit,rfl⟩
    exact compose ok (bind_pure.mpr ⟨_,hit,rfl⟩)

theorem entry_iff {e : Entry} {bs : Bytes} :
    Entry.parser.accepts e bs ↔
      ∃ header, lengths.accepts (e.ptr,e.head.length) header ∧ bs = header++e.head := by
  constructor
  · rintro ⟨_,_,_,ok,rest,rfl⟩
    obtain ⟨_,hit,rfl⟩ := bind_pure.mp rest
    obtain ⟨_,field,rfl⟩ := blob_iff.mp hit
    exact ⟨_,lead_iff.mpr ⟨_,_,ok,field,rfl⟩,(List.append_assoc ..).symm⟩
  · rintro ⟨_,pair,rfl⟩
    obtain ⟨_,_,ok,field,rfl⟩ := lead_iff.mp pair
    rw [List.append_assoc]
    exact compose ok (bind_pure.mpr ⟨_,blob_iff.mpr ⟨_,field,rfl⟩,rfl⟩)

def Item (r : Row) (bs : Bytes) :=
  ∃ e, Entry.parser.accepts e bs ∧ recover e = some r

def wide (s : Region) : Option (Row × Nat) := do
  let (e,n) ← s.probe Entry.parser 617
  let r ← recover e
  return (r,n)

def staged (s : Region) : Option (Row × Nat) := do
  let ((ptr,len),d) ← s.probe lengths 18
  if d+len ≤ s.count ∧ len ≤ 599 then
    let r ← recover ⟨ptr,(s.advance d).sample len⟩
    return (r,d+len)
  else none

def Complete (s : Region) (r : Row) (n : Nat) :=
  ∃ bs tail, Item r bs ∧ bs.length = n ∧ s.bytes = bs++tail

variable {s : Region} {r : Row} {n : Nat}

theorem wide_iff : wide s = some (r,n) ↔ Complete s r n := by
  constructor
  · intro got
    obtain ⟨⟨e,j⟩,hit,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨v,read,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨_,_,ok,len,_,endEq⟩ := Region.probe_iff.mp hit
    exact ⟨_,_,⟨_,ok,read⟩,len,endEq⟩
  · rintro ⟨bs,tail,⟨e,ok,read⟩,rfl,endEq⟩
    have hit : s.probe Entry.parser 617 = some (e,bs.length) :=
      Region.probe_iff.mpr ⟨_,_,ok,rfl,(entry_width ok read).2,endEq⟩
    simp [wide,hit,read]

theorem staged_iff : staged s = some (r,n) ↔ Complete s r n := by
  constructor
  · intro got
    obtain ⟨⟨⟨ptr,len⟩,d⟩,hit,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨header,rest,ok,rfl,_,eq⟩ := Region.probe_iff.mp hit
    dsimp only at more
    split at more
    next fits =>
      obtain ⟨v,read,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      rw [Region.sample_eq,Region.drop_eq,eq,List.drop_left] at read
      have enough := congrArg List.length eq
      rw [Region.count_eq,List.length_append] at enough
      have length : (rest.take len).length = len := List.length_take_of_le (by omega)
      have one : Entry.parser.accepts ⟨ptr,rest.take len⟩ (header++rest.take len) :=
        entry_iff.mpr ⟨_,by simp only [length];exact ok,rfl⟩
      exact ⟨_,rest.drop len,⟨_,one,read⟩,by rw [List.length_append,length],
        by rw [List.append_assoc,List.take_append_drop,eq]⟩
    next => contradiction
  · rintro ⟨bs,tail,⟨e,ok,read⟩,rfl,eq⟩
    obtain ⟨header,both,rfl⟩ := entry_iff.mp ok
    have len : header.length ≤ 18 := by
      obtain ⟨_,_,a,b,rfl⟩ := lead_iff.mp both
      rw [List.length_append];have := Varint.bound a;have := Varint.bound b;omega
    have first : s.probe lengths 18 = some ((e.ptr,e.head.length),header.length) :=
      Region.probe_iff.mpr ⟨_,e.head++tail,both,rfl,len,by rw [eq,List.append_assoc]⟩
    have count := congrArg List.length eq
    rw [Region.count_eq,List.length_append,List.length_append] at count
    have enough : header.length+e.head.length ≤ s.count := by omega
    have next : (s.advance header.length).sample e.head.length = e.head := by
      rw [Region.sample_eq,Region.drop_eq,eq,List.append_assoc,List.drop_left,List.take_left]
    simp only [staged,first,Option.bind_eq_bind,Option.bind_some,
      ite_eq_left (And.intro enough (copy_width read).2),next]
    simp [read]

theorem same (s : Region) : staged s = wide s := by
  apply Option.ext
  rintro ⟨r,n⟩
  rw [wide_iff,staged_iff]

end RCompress.Container.Access
