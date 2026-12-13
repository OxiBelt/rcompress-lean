import RCompress.Cost.CategoryLimit

namespace RCompress.Brotli.Limit
open Wire

variable {bs r : Bits} {m n t i k : Nat} {c : Code}

theorem rle (ok : mapRLE.run bs = some (m,r)) :
    m ≤ 16 ∧ bs.length ≤ 5+r.length := by
  rw [mapRLE,Grammar.run_bind] at ok
  obtain ⟨⟨b,_⟩,flag,more⟩ := Option.bind_eq_some_iff.mp ok
  have := bit flag
  dsimp only at more;split at more
  · rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,read,eq⟩ := Option.bind_eq_some_iff.mp more
    have := field read
    cases eq;omega
  · cases more;omega

theorem run (bound : Short c 15) (small : m ≤ 16)
    (ok : (mapRun c m).run bs = some ((i,k),r)) : bs.length ≤ 15*k+r.length := by
  rw [mapRun,Grammar.run_bind] at ok
  obtain ⟨⟨s,_⟩,head,more⟩ := Option.bind_eq_some_iff.mp ok
  have := word bound head
  dsimp only at more;split at more
  · cases more;omega
  split at more
  next repeatCount =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,value,eq⟩ := Option.bind_eq_some_iff.mp more
    have := field value
    have all : ∀ j : Fin 17, 15+j.val ≤ 15*2^j.val := by decide +kernel
    have cost : 15+s ≤ 15*2^s := all ⟨s,by omega⟩
    cases eq;omega
  next => cases more;omega

theorem runs (bound : Short c 15) (small : m ≤ 16) {xs : List (Nat × Nat)}
    (ok : (mapRuns c m n).run bs = some (xs,r)) : bs.length ≤ 15*n+r.length := by
  induction n using Nat.strongRecOn generalizing bs xs with
  | ind n ih =>
    rw [mapRuns] at ok
    split at ok
    · cases ok;omega
    rw [Grammar.run_bind] at ok
    obtain ⟨⟨⟨_,k⟩,_⟩,read,next⟩ := Option.bind_eq_some_iff.mp ok
    have cost := run bound small read
    dsimp only at next;split at next
    next good =>
      rw [Grammar.run_bind] at next
      obtain ⟨⟨_,_⟩,tail,last⟩ := Option.bind_eq_some_iff.mp next
      cases last
      have rest := ih (n-k) (by omega) tail
      omega
    next => contradiction

def mapBits (size : Nat) := 5 + allowance 272 + 15*size + 1

theorem mapRead {out : Array Nat} (lo : 1 ≤ t) (hi : t ≤ 256)
    (ok : (contextMap n t).run bs = some (out,r)) :
    bs.length ≤ mapBits n+r.length := by
  rw [contextMap] at ok
  split at ok
  · cases ok;omega
  simp only [Grammar.run_bind] at ok
  obtain ⟨⟨rleLen,_⟩,first,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨tree,_⟩,second,more⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,_⟩,third,last⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨mtf,_⟩,flag,_rest⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨upper,a⟩ := rle first
  obtain ⟨b,bound⟩ := unrestricted (by omega) (by omega) second
  have c := runs bound upper third
  have d := bit flag
  dsimp only at _rest
  split at _rest
  · rw [Grammar.run_bind] at _rest
    obtain ⟨⟨_,_⟩,dec,finish⟩ := Option.bind_eq_some_iff.mp _rest
    have e := congrArg List.length (require_iff.mp dec).2
    dsimp only at finish
    split at finish
    · cases finish;simp only [allowance,mapBits] at *;omega
    · contradiction
  · simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some] at _rest
    split at _rest
    · cases _rest;simp only [allowance,mapBits] at *;omega
    · contradiction

end RCompress.Brotli.Limit
