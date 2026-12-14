import RCompress.Cost.EntryStop

namespace RCompress.Container.Access.Region
open Wire

def segment (s : Region) : Option Region := do
  let (n,m) ← s.integer
  if m+n ≤ s.count then return (s.advance m).initial n else none

def Block (s : Region) (word : Bytes) :=
  ∃ field rest, Varint.field.accepts word.length field ∧ s.bytes = field++word++rest

theorem segment_iff {s : Region} {word : Bytes} :
    (∃ r, segment s = some r ∧ r.bytes = word) ↔ Block s word := by
  constructor
  · rintro ⟨r,ok,rfl⟩
    obtain ⟨⟨n,m⟩,read,finish⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨field,rest,pos,rfl,eq⟩ := integer_iff.mp read
    dsimp only at finish
    split at finish
    next bound =>
      cases finish
      have len := congrArg List.length eq
      rw [count_eq,List.length_append] at len
      rw [start_eq,drop_eq,eq,List.drop_left]
      refine ⟨field,rest.drop n,?_,?_⟩
      · rw [List.length_take_of_le (by omega : n ≤ rest.length)];exact pos
      · rw [List.append_assoc,List.take_append_drop];exact eq
    next => contradiction
  · rintro ⟨field,rest,pos,eq⟩
    have read : s.integer = some (word.length,field.length) :=
      integer_iff.mpr ⟨_,word++rest,pos,rfl,by rw [eq,List.append_assoc]⟩
    have len := congrArg List.length eq
    simp only [count_eq,List.length_append] at len
    have le : field.length + word.length ≤ s.count := by omega
    exact ⟨(s.advance field.length).initial word.length,by simp [segment,read,le],
      by rw [start_eq,drop_eq,eq,List.append_assoc,List.drop_left,List.take_left]⟩

def entries (s : Region) : Option (Nat × Region) := do
  let body ← s.segment
  if body.sample 1 = [9] then
    let (ptr,n) ← (body.advance 1).integer
    return (ptr,(body.advance 1).advance n)
  else none

theorem entries_iff {s : Region} {ptr : Nat} {items : Bytes} :
    (∃ r, entries s = some (ptr,r) ∧ r.bytes = items) ↔
      ∃ repeated, Varint.field.accepts ptr repeated ∧ Block s (9::(repeated++items)) := by
  constructor
  · rintro ⟨r,ok,rfl⟩
    obtain ⟨body,hit,more⟩ := Option.bind_eq_some_iff.mp ok
    split at more
    next tag =>
      obtain ⟨⟨d,n⟩,read,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      obtain ⟨pre,rest,valid,rfl,eq⟩ := integer_iff.mp read
      refine ⟨pre,valid,segment_iff.mp ⟨body,hit,?_⟩⟩
      rw [drop_eq,eq,List.drop_left,← eq,drop_eq]
      rw [sample_eq] at tag
      have whole := List.take_append_drop 1 body.bytes
      rw [tag] at whole
      exact whole.symm
    next => contradiction
  · rintro ⟨pre,valid,ok⟩
    obtain ⟨body,hit,eq⟩ := segment_iff.mpr ok
    have tag : body.sample 1 = [9] := by rw [sample_eq,eq];rfl
    have split : (body.advance 1).bytes = pre++items := by rw [drop_eq,eq];rfl
    have read : (body.advance 1).integer = some (ptr,pre.length) :=
      integer_iff.mpr ⟨_,_,valid,rfl,split⟩
    refine ⟨(body.advance 1).advance pre.length,?_,?_⟩
    · simp only [entries,hit,Option.bind_eq_bind,Option.bind_some,ite_eq_left tag,read,Option.pure_def]
    · rw [drop_eq,split,List.drop_left]

end RCompress.Container.Access.Region
