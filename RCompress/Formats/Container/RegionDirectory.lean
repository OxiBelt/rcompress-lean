import RCompress.Formats.Container.EntryRegion

namespace RCompress.Container.Access
open Wire

def fromOffset (a : Array UInt8) (ptr : Nat) := (Region.entire a).advance ptr

theorem from_eq (a : Array UInt8) (ptr : Nat) :
    (fromOffset a ptr).bytes = a.toList.drop ptr := by
  rw [fromOffset,Region.drop_eq]
  simp [Region.entire,Region.bytes,List.take_of_length_le (by simp : a.toList.length ≤ a.size)]

variable {a : Array UInt8} {ptr : Nat} {d : Directory}

theorem seek_iff (pos : ptr ≠ 0) :
    seek a ptr = some (some d) ↔
      ∃ t, (fromOffset a ptr).entries = some (d.repeated,t) ∧
        ByteGrammar.Sequence Entry.parser d.entries t.bytes := by
  rw [seek,ite_eq_right pos]
  constructor
  · intro run
    obtain ⟨c,chunk,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨pre,wire,tail,ok,eq,rfl⟩ := read_iff.mp chunk
    split at more
    next dir kind =>
      cases more
      obtain ⟨size,_,piece,len,rfl⟩ := ok
      rw [kind] at piece
      cases piece with
      | directory spec =>
        obtain ⟨repeated,items,read,words,rfl⟩ := spec
        have block : (fromOffset a pre.length).Block (9::(repeated++items)) := by
          refine ⟨c.lengthField,tail,by rw [len];exact size,?_⟩
          rw [from_eq,eq,List.append_assoc pre,List.drop_left]
        obtain ⟨target,h,hit⟩ := Region.entries_iff.mpr ⟨_,read,block⟩
        exact ⟨target,h,by rwa [hit]⟩
    next => contradiction
  · rintro ⟨t,got,word⟩
    obtain ⟨repeated,read,digits,tail,size,eq⟩ :=
      (Region.entries_iff (items := t.bytes)).mp ⟨_,got,rfl⟩
    rw [from_eq] at eq
    have inside : ptr ≤ a.toList.length := by
      have len := congrArg List.length eq
      simp only [List.length_drop,List.length_append,List.length_cons] at len
      omega
    let body := 9::(repeated++t.bytes)
    let c := Chunk.mk digits body.length (.directory d)
    have actual : readAt a ptr = some c := by
      refine read_iff.mpr ⟨a.toList.take ptr,digits++body,tail,
        ⟨size,body,.directory ⟨_,_,read,word,rfl⟩,rfl,rfl⟩,?_,(List.length_take_of_le inside).symm⟩
      rw [List.append_assoc,← eq,List.take_append_drop]
    rw [actual];rfl

end RCompress.Container.Access
