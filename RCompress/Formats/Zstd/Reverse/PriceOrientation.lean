import RCompress.Formats.Zstd.Reverse.DeferredEntry
import RCompress.Formats.Zstd.Reverse.AnchorTight

namespace RCompress.Zstd.Backward.Deferred.Reduce
open Anchor

def third (a b c : Nat) (pos last : Bool) : Entry :=
  ⟨.two a b,c,pos,last⟩

theorem exchange (r : Repeats) {a b : Nat} (diff : a ≠ b) :
    ((Prior.two a b).enter r).third = ((Prior.two b a).enter r).third := by
  cases r
  unfold Prior.enter Zstd.move
  grind

variable {a b c : Nat}

theorem formula (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pos last : Bool) (r : Repeats) (l : Nat) :
    (third a b c pos last).pay r l =
      if c = ((Prior.two a b).enter r).third ∨ (pos = false ∧ c+1 = a)
      then charge last 2 else charge last (c+3) := by
  have ⟨u,v⟩ := Prior.pair r ab
  have tie := (Anchor.jump last).2.1
  cases pos <;>
    simp only [third,Entry.pay,Entry.value,least,Entry.literals,u,v,Ne.symm ac,Ne.symm bc,
      reduceCtorEq,ite_false,ite_true] <;>
    grind

theorem known (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (shift : c+1 = a)
    (last : Bool) (r : Repeats) (l : Nat) :
    (third a b c false last).pay r l = charge last 2 := by
  rw [formula ab ac bc,ite_eq_left (.inr ⟨rfl,shift⟩)]

theorem rest (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {pos : Bool} (ok : ¬(pos = false ∧ c+1 = a)) (last : Bool) (r : Repeats) (l : Nat) :
    (third a b c pos last).pay r l = (third b a c true last).pay r l := by
  rw [formula ab ac bc,formula ab.symm bc ac,exchange r ab]
  simp [ok]

theorem necessary :
    (third 5 6 4 false true).pay Zstd.initial 0 ≠ (third 6 5 4 false true).pay Zstd.initial 0 ∧
    (third 5 6 4 false true).pay Zstd.initial 0 ≠ (third 5 6 4 true true).pay Zstd.initial 0 := by
  decide +kernel

end RCompress.Zstd.Backward.Deferred.Reduce
