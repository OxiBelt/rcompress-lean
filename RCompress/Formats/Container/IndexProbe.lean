import RCompress.Formats.Container.IndexRegion

namespace RCompress.Container.Access.Region
open Wire

def probe {α : Type} (s : Region) (g : ByteGrammar α) (n : Nat) :=
  (g.run (s.sample n)).map fun (x,m,_) => (x,m)

variable {α : Type} {g : ByteGrammar α} {s : Region} {n d : Nat} {x : α}

theorem probe_iff : s.probe g n = some (x,d) ↔
    ∃ raw tail, g.accepts x raw ∧ raw.length = d ∧ d ≤ n ∧ s.bytes = raw++tail := by
  rw [probe,sample_eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨y,w,rest⟩,got,eq⟩
    cases eq
    obtain ⟨raw,ok,rfl,split⟩ := ByteGrammar.run_iff.mp got
    have len := congrArg List.length split
    rw [List.length_take,List.length_append] at len
    exact ⟨raw,rest++s.bytes.drop n,ok,rfl,by omega,
      by rw [← List.append_assoc,← split,List.take_append_drop]⟩
  · rintro ⟨raw,tail,ok,rfl,fit,eq⟩
    rw [eq,List.take_append,List.take_of_length_le fit]
    exact ⟨_,ByteGrammar.emit ok _,rfl⟩

def integer (s : Region) := s.probe Varint.field 9

theorem integer_iff : s.integer = some (n,d) ↔
    ∃ raw tail, Varint.field.accepts n raw ∧ raw.length = d ∧ s.bytes = raw++tail := by
  rw [integer,probe_iff]
  constructor
  · rintro ⟨raw,tail,pos,rfl,_,eq⟩;exact ⟨_,_,pos,rfl,eq⟩
  · rintro ⟨raw,tail,pos,rfl,eq⟩;exact ⟨_,_,pos,rfl,pos.2,eq⟩

theorem fits (hit : s.integer = some (n,d)) : 0 < d ∧ d ≤ 9 ∧ d ≤ s.count := by
  obtain ⟨raw,tail,ok,rfl,eq⟩ := integer_iff.mp hit
  have len := congrArg List.length eq
  rw [count_eq,List.length_append] at len
  have := Varint.bound ok
  omega

end RCompress.Container.Access.Region
