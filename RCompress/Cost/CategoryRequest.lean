import RCompress.Cost.CodingLimit

namespace RCompress.Brotli.Limit
open Wire

variable {a b : Category} {c : Coding} {bs r : Bits}

theorem switched (ok : BoundedCat a) (hit : a.request.run bs = some (b,r)) :
    bs.length ≤ 54+r.length ∧ BoundedCat b := by
  rw [Category.request] at hit
  split at hit
  · cases hit;exact ⟨by omega,ok⟩
  next sw codes =>
    split at hit
    · cases hit;exact ⟨by omega,ok⟩
    obtain ⟨types,counts⟩ := ok.2.2 sw codes
    simp only [Grammar.run_bind] at hit
    obtain ⟨⟨_,_⟩,tag,more⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at more
    obtain ⟨⟨_,_⟩,amount,finish⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at finish
    split at finish
    · cases finish
      have := word types tag
      have := count counts amount
      exact ⟨by omega,ok⟩
    · contradiction

theorem ofBook {cs : Array Code} {b : Code} {k : Nat} (ok : ShortArray cs)
    (got : (Grammar.requireSome cs[k]?).run bs = some (b,r)) : Short b 15 ∧ bs = r :=
  ⟨ok _ (Array.mem_of_getElem? (require_iff.mp got).1),(require_iff.mp got).2⟩

theorem fromMap {cs : Array Code} {b : Code} {i : Option Nat} (ok : ShortArray cs)
    (got : (Grammar.requireSome (i.bind fun k => cs[k]?)).run bs = some (b,r)) :
    Short b 15 ∧ bs = r := by
  obtain ⟨_,_,held⟩ := Option.bind_eq_some_iff.mp (require_iff.mp got).1
  exact ⟨ok _ (Array.mem_of_getElem? held),(require_iff.mp got).2⟩

theorem symbol {t : ContextTables} {x y : UInt8} {rev : Bytes}
    {n : Nat} {i : Inserted} (ok : Table c) (good : BoundedCat a)
    (hit : (literals t c a x y rev n).run bs = some (i,r)) :
    bs.length ≤ 69*n+r.length ∧ BoundedCat i.category := by
  induction n generalizing x y rev bs a with
  | zero => cases hit;exact ⟨by omega,good⟩
  | succ n ih =>
    simp only [literals,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at hit
    obtain ⟨_,_,requested,_,_,mode,_,_,tree,_,_,got,more⟩ := hit
    split at more
    next =>
      obtain ⟨len,live⟩ := switched good requested
      obtain ⟨_,rfl⟩ := require_iff.mp mode
      obtain ⟨bound,rfl⟩ := fromMap ok.literals tree
      have price := word bound got
      obtain ⟨cost,last⟩ := ih live more
      exact ⟨by omega,last⟩
    next => contradiction

end RCompress.Brotli.Limit
