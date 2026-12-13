import RCompress.Cost.CategoryLimit
import RCompress.Core.ReadLimit

namespace RCompress.Brotli.Limit
open Wire

variable {flag : Bool} {bs r : Bits} {n : Nat}

theorem opening (shared : Bool) : (window shared).Bounded (if shared then 14 else 7) := by
  intro w xs ok
  have read := (window shared).run_append ok []
  rw [List.append_nil,window,Grammar.run_bind] at read
  obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp read
  have := bit one
  dsimp only at more;split at more
  next =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,p,rest⟩ := Option.bind_eq_some_iff.mp more
    have := field p
    dsimp only at rest;split at rest
    · cases rest;split <;> simp only [List.length_nil] at * <;> omega
    rw [Grammar.run_bind] at rest
    obtain ⟨⟨_,_⟩,s,tail⟩ := Option.bind_eq_some_iff.mp rest
    have := field s
    dsimp only at tail;split at tail
    · cases tail;split <;> simp only [List.length_nil] at * <;> omega
    split at tail
    · cases tail;split <;> simp only [List.length_nil] at * <;> omega
    split at tail
    next ext =>
      rw [Grammar.run_bind] at tail
      obtain ⟨⟨_,_⟩,value,next⟩ := Option.bind_eq_some_iff.mp tail
      have := bit value
      dsimp only at next;rw [Grammar.run_bind] at next
      obtain ⟨⟨_,_⟩,digit,last⟩ := Option.bind_eq_some_iff.mp next
      have := field digit
      dsimp only at last
      split at last
      · cases last;rw [ite_eq_left ext];simp only [List.length_nil] at *;omega
      · contradiction
    next => contradiction
  next => cases more;split <;> simp only [List.length_nil] at * <;> omega

theorem metadata (got : skipped.run bs = some (n,r)) : bs.length ≤ 27+r.length := by
  rw [skipped,Grammar.run_bind] at got
  obtain ⟨⟨_,_⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
  have := bit head
  dsimp only at more;split at more
  · contradiction
  rw [Grammar.run_bind] at more
  obtain ⟨⟨_,_⟩,size,read⟩ := Option.bind_eq_some_iff.mp more
  have := field size
  dsimp only at read;split at read
  · cases read;omega
  rw [Grammar.run_bind] at read
  obtain ⟨⟨_,_⟩,part,tail⟩ := Option.bind_eq_some_iff.mp read
  have := field part
  dsimp only at tail
  split at tail
  · contradiction
  · cases tail;omega

theorem sizeField {h : Header} (got : (details flag).run bs = some (h,r)) :
    bs.length ≤ 29+r.length := by
  rw [details,Grammar.run_bind] at got
  obtain ⟨⟨_,_⟩,typeTag,more⟩ := Option.bind_eq_some_iff.mp got
  have := field typeTag
  dsimp only at more;split at more
  next =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,read,eq⟩ := Option.bind_eq_some_iff.mp more
    have := metadata read
    cases eq;omega
  next =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,read,tail⟩ := Option.bind_eq_some_iff.mp more
    have := field read
    dsimp only at tail
    split at tail
    · contradiction
    split at tail
    · cases tail;omega
    rw [Grammar.run_bind] at tail
    obtain ⟨⟨_,_⟩,last,done⟩ := Option.bind_eq_some_iff.mp tail
    have := bit last
    dsimp only at done
    split at done <;> cases done <;> omega

theorem outer : header.Bounded 31 := by
  intro h xs ok
  have read := header.run_append ok []
  rw [List.append_nil,header,Grammar.run_bind] at read
  obtain ⟨⟨_,_⟩,first,more⟩ := Option.bind_eq_some_iff.mp read
  have := bit first
  dsimp only at more;split at more
  next =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,second,tail⟩ := Option.bind_eq_some_iff.mp more
    have := bit second
    dsimp only at tail;split at tail
    · cases tail;simp only [List.length_nil] at *;omega
    · have := sizeField tail;simp only [List.length_nil] at *;omega
  next =>
    have := sizeField more;simp only [List.length_nil] at *;omega

end RCompress.Brotli.Limit
