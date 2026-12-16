import RCompress.Formats.Zstd.Templates.Schedule.LogOrdering

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def exitState (s : State) : List Mark → State
  | [] => s
  | m::ms => exitState (some m.origin) ms

def translate (right : Nat) (marks : List Mark) :=
  marks.map (fun m => {m with remaining := m.remaining+right})

variable {s : State} {js ks : List Job} {ms ns : List Mark} {n m : Nat}

theorem translate_cons (right i : Nat) (a : Origin) (ms : List Mark) :
    translate right (⟨i,a⟩::ms) = ⟨i+right,a⟩ :: translate right ms := rfl

theorem link (left : Route s js ms n) (right : Route (exitState s ms) ks ns m) :
    Route s (js++ks) (translate ks.length ms ++ ns) (n+m) := by
  induction left with
  | nil =>
    rw [Nat.zero_add]
    exact right
  | keep _ ih =>
    rw [Nat.add_assoc]
    exact .keep (ih right)
  | @use s j js ms n a ok left ih =>
    rw [translate_cons,List.cons_append,← List.length_append,Nat.add_assoc]
    exact .use ok (ih right)

theorem separate (h : Route s (js++ks) ms n) :
    ∃ l r i j, Route s js l i ∧ Route (exitState s l) ks r j ∧
      ms = translate ks.length l ++ r ∧ n = i+j := by
  induction js generalizing s ms n with
  | nil => exact ⟨[],ms,0,n,.nil _,h,rfl,(Nat.zero_add _).symm⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | keep tail =>
      obtain ⟨l,r,i,j,one,two,rfl,rfl⟩ := ih tail
      exact ⟨_,_,_,_,.keep one,two,rfl,(Nat.add_assoc ..).symm⟩
    | use ok tail =>
      obtain ⟨l,r,i,j,one,two,rfl,rfl⟩ := ih tail
      refine ⟨_,_,_,_,.use ok one,two,?_,(Nat.add_assoc ..).symm⟩
      rw [List.length_append]
      rfl

end RCompress.Zstd.Templates.Schedule
