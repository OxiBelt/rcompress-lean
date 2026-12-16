import RCompress.Formats.Zstd.Reverse.DeferredEntry

namespace RCompress.Zstd.Backward.Deferred
open Anchor

inductive Result where
  | waiting (x : Entry)
  | paid (n : Nat)
  deriving DecidableEq, Repr, BEq

def Result.cost (r : Repeats) (l : Nat) : Result → Nat
  | .waiting x => x.pay r l
  | .paid n => n

def Entry.update (d : Nat) (x : Entry) : Result :=
  if x.prior.has d then .waiting x else
  match x.prior with
  | .zero =>
    if d = x.target then .paid (charge x.last 1)
    else .waiting {x with prior := .one d}
  | .one a =>
    if d = x.target then .paid (charge x.last (if x.positive then 2 else 1))
    else .waiting {x with prior := .two a d}
  | .two a b =>
    .paid (charge x.last (least ⟨a,b,d⟩ ⟨if x.positive then 1 else 0,x.target⟩))

theorem Entry.correct {x : Entry} (valid : x.Valid) (d : Nat) (r : Repeats) (l : Nat) :
    Result.cost r l (x.update d) = x.pay (Zstd.move r d) 0 := by
  by_cases old : x.prior.has d
  · have active : x.prior ≠ .zero := by intro e;rw [e] at old;contradiction
    rw [update,ite_eq_left old,Result.cost,irrelevant active r l 0]
    simp only [pay,value,Prior.same _ old]
  obtain ⟨prior,z,pos,last⟩ := x
  simp only at old
  rw [update,ite_eq_right old]
  cases prior with
  | zero =>
    by_cases hit : d = z
    · subst z
      simp [Result.cost,pay,value,least,Prior.enter,Anchor.first]
    · simp [hit,Result.cost,pay,value,Prior.enter,literals]
  | one a =>
    by_cases hit : d = z
    · subst z
      have key : a ≠ d := fun e => old e.symm
      have both := Prior.pair r key
      change (Zstd.move (Zstd.move r d) a).first = a ∧
        (Zstd.move (Zstd.move r d) a).second = d at both
      cases pos <;> simp [Result.cost,pay,value,least,Prior.enter,literals,both.1,both.2,Ne.symm key]
    · simp [hit,Result.cost,pay,value,Prior.enter,literals]
  | two a b =>
    have diff : a ≠ b := valid.1
    simp [Result.cost,pay,value,literals,Prior.full r diff old]

end RCompress.Zstd.Backward.Deferred
