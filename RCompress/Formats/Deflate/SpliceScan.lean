import RCompress.Formats.Deflate.SpliceWidth

namespace RCompress.Deflate.Splice
open Wire LZ

variable {ll dd : Alphabet}

def walk (m : Prices ll dd) : Nat → Bits → List Token → Nat →
    Option (List Token × Nat × Bits)
  | 0,_,_,_ => none
  | fuel+1,bs,acc,k => do
    let (i,rest) ← readItem ll dd bs
    let n := k + m.cost i
    match i with
    | none => return (acc.reverse,n,rest)
    | some t => walk m fuel rest (t::acc) n

theorem walked (m : Prices ll dd) (fuel : Nat) (bs : Bits) (acc : List Token) (k : Nat) :
    walk m fuel bs acc k = (readBody ll dd fuel bs).map fun p =>
      (acc.reverse++p.1,k+(body ll dd p.1).length,p.2) := by
  induction fuel generalizing bs acc k with
  | zero => rfl
  | succ f ih =>
    rw [walk,readBody]
    cases h : readItem ll dd bs with
    | none => rfl
    | some pair =>
      obtain ⟨i,tail⟩ := pair
      obtain ⟨ok,_⟩ := readItem_sound h
      cases i with
      | none =>
        simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,
          m.correct _ ok,List.append_nil,body]
      | some t =>
        simp only [Option.bind_eq_bind,Option.bind_some,ih,m.correct _ ok]
        cases e : readBody ll dd f tail with
        | none => rfl
        | some p =>
          simp only [Option.bind_some,Option.pure_def,Option.map_some,List.reverse_cons,
            List.append_assoc,List.singleton_append,body,List.length_append,Nat.add_assoc]

def entropy (m : Prices ll dd) (fuel : Nat) (bs : Bits) := do
  let (ts,n,rest) ← walk m fuel bs [] 0
  return (ts,bs.take n,rest)

variable {ts : List Token} {fuel : Nat} {bs front rest : Bits}

theorem payload (m : Prices ll dd) :
    entropy m fuel bs = some (ts,front,rest) ↔
    ts.length < fuel ∧ BodySpec ll dd ts front ∧ bs = front ++ rest := by
  simp only [entropy,walked,List.reverse_nil,List.nil_append,Nat.zero_add]
  constructor
  · intro h
    obtain ⟨_,hit,last⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ys,tail⟩,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨ok,rfl,bound⟩ := readBody_sound read
    cases last
    rw [List.take_left]
    exact ⟨bound,body_encoding.mpr ⟨ok,rfl⟩,rfl⟩
  · rintro ⟨less,spec,rfl⟩
    obtain ⟨valid,rfl⟩ := body_encoding.mp spec
    rw [readBody_emit valid less,Option.map_some]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.take_left]

end RCompress.Deflate.Splice
