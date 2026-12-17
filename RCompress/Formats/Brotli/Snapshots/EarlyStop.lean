import RCompress.Formats.Brotli.Snapshots.SinglePass
import RCompress.Formats.Brotli.Snapshots.SupportFailure

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Online

theorem more (xs ys : List UInt64) :
    (support xs).length ≤ (support (xs++ys)).length :=
  smallest xs _ fun _ h => coverage _ (List.mem_append.mpr (.inl h))

theorem blocked {k : Nat} {s : Buffer} {seen : List UInt64} {x : UInt64}
    (ok : bufferOK k seen s) (bad : add k s x = none) :
    (support (seen++[x])).length = k+1 := by
  obtain ⟨table,size,_⟩ := ok
  dsimp only [add] at bad
  split at bad
  · contradiction
  next miss =>
    split at bad
    · contradiction
    next full =>
      have absent : x ∉ s.table.toList := by
        intro h
        exact miss (Array.idxOf_lt_size_iff.mpr (by simpa using h))
      have len := sizeEq (extended table absent)
      rw [List.length_append,List.length_singleton,Array.length_toList] at len
      omega

theorem abort {k : Nat} {s : Buffer} {seen xs : List UInt64}
    (ok : bufferOK k seen s) (bad : feed k s xs = none) :
    ∃ pre x post, xs = pre++x::post ∧ (support (seen++pre++[x])).length = k+1 ∧
      (∃ a, feed k s pre = some a ∧ add k a x = none) := by
  induction xs generalizing s seen with
  | nil => contradiction
  | cons x xs ih =>
    change ((add k s x).bind fun next => feed k next xs) = none at bad
    cases h : add k s x with
    | none =>
      exact ⟨[],x,xs,rfl,by simpa using blocked ok h,s,rfl,h⟩
    | some a =>
      rw [h,Option.bind_some] at bad
      obtain ⟨pre,y,post,rfl,len,b,ran,stop⟩ := ih (step ok h) bad
      refine ⟨x::pre,y,post,rfl,by simpa using len,b,?_,stop⟩
      change ((add k s x).bind fun next => feed k next pre) = some b
      rw [h,Option.bind_some,ran]

theorem failed (k : Nat) (vs : List UInt64) :
    build k vs = none ↔ k < (support vs).length := by
  constructor
  · intro no
    obtain ⟨pre,x,post,rfl,len,_⟩ := abort (empty k) no
    have inc := more (pre++[x]) post
    rw [List.nil_append] at len
    rw [len] at inc
    simpa using Nat.lt_of_succ_le inc
  · intro lt
    cases h : build k vs with
    | none => rfl
    | some b =>
      obtain ⟨table,size,_⟩ := invariant h
      have eq := sizeEq table
      rw [Array.length_toList] at eq
      omega

theorem equivalent (k : Nat) (vs : List UInt64) :
    build k vs = none ↔ limited k vs = none := by rw [failed,failure]

end Online

end Palette

end RCompress.Brotli.Snapshots
