import RCompress.Cost.CategoryRequest
import RCompress.Spec.LiteralStep

namespace RCompress.Brotli.Limit
open Wire

variable {s a : Category} {c : Coding} {bs r : Bits} {cmd : Command} {i : Nat}
  {t : ContextTables} {x y z : UInt8}

theorem commandBits (coded : Table c) (ok : BoundedCat s)
    (hit : (command c s).run bs = some ((cmd,a),r)) :
    bs.length ≤ 117+r.length ∧ (cmd.insert = 0 → bs.length ≤ 93+r.length) ∧ BoundedCat a := by
  simp only [command,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at hit
  obtain ⟨_,_,req,_,_,tree,_,_,symbol,last⟩ := hit
  split at last
  next =>
    obtain ⟨_,live⟩ := switched ok req
    have head := (switched ok req).1
    obtain ⟨bound,rfl⟩ := ofBook coded.commands tree
    have fee := word bound symbol
    simp only [Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at last
    obtain ⟨_,_,len,done⟩ := last
    cases done
    simp only [commandLengths,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at len
    obtain ⟨_,_,insert,_,_,copy,eq⟩ := len
    cases eq
    have left := bandSize (by decide +kernel : ∀ b ∈ inserts, b.width ≤ 24) insert
    have right := bandSize (by decide +kernel : ∀ b ∈ copies, b.width ≤ 24) copy
    refine ⟨by omega,?_,live⟩
    intro zero
    obtain ⟨_,proof,cut⟩ := (Grammar.run_iff ..).mp insert
    have pay := (Band.extra_iff inserts_ok).mp proof
    dsimp only at zero
    rw [pay.2.2.2,zero,show Band.tailBits inserts 0 = [] by decide +kernel,List.nil_append] at cut
    subst_vars;omega
  next => contradiction

theorem literalBits (coded : Table c) (ok : BoundedCat s)
    (hit : (Micro.next t c s x y).run bs = some ((z,a),r)) :
    bs.length ≤ 69+r.length ∧ BoundedCat a := by
  simp only [Micro.next,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at hit
  obtain ⟨_,_,requested,_,_,mode,_,_,tree,_,_,got,more⟩ := hit
  split at more
  · cases more
    obtain ⟨len,live⟩ := switched ok requested
    obtain ⟨_,rfl⟩ := require_iff.mp mode
    obtain ⟨bound,rfl⟩ := fromMap coded.literals tree
    have price := word bound got
    exact ⟨by omega,live⟩
  · contradiction

end RCompress.Brotli.Limit
