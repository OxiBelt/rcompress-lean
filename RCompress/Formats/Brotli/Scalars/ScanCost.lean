import RCompress.Formats.Brotli.Scalars.OnlineMatching

namespace RCompress.Brotli.Scalars

namespace Mask

structure Cost where
  pairs : Nat
  suffix : Nat
  deriving Repr, BEq

/-- Charge one per paired group and the full shorter suffix for
    the equality test. Include the current group even on rejection. -/
def cost (every : Bool) (s : Mask) (xs ys : Bytes) : Cost :=
  if s = reject ∨ xs = [] ∨ ys = [] then ⟨0,0⟩ else
    let a := Scalars.width xs
    let b := Scalars.width ys
    let t := meet s (check (xs.take a) (ys.take b))
    let left := xs.drop a
    let right := ys.drop b
    if every then
      let tail := cost every t left right
      ⟨tail.pairs+1,tail.suffix⟩
    else ⟨1,min left.length right.length⟩
termination_by xs.length
decreasing_by
  have := positiveWidth xs
  have nz := List.length_pos_iff.mpr (show xs ≠ [] by simp_all)
  rw [List.length_drop];omega

theorem bounds (every : Bool) (s : Mask) (xs ys : Bytes) :
    let k := cost every s xs ys
    k.pairs+k.suffix ≤ min xs.length ys.length ∧
    k.pairs ≤ min (groups xs).length (groups ys).length ∧
    (every = false → k.pairs ≤ 1) ∧ (every → k.suffix = 0) := by
  rw [cost]
  split
  next => simp
  next run =>
    have x : xs ≠ [] := fun e => run (.inr (.inl e))
    have y : ys ≠ [] := fun e => run (.inr (.inr e))
    have px := positiveWidth xs
    have py := positiveWidth ys
    have xx := List.length_pos_iff.mpr x
    have yy := List.length_pos_iff.mpr y
    rw [groups.eq_1 xs,groups.eq_1 ys,ite_eq_right x,ite_eq_right y,
      List.length_cons,List.length_cons]
    cases every with
    | false =>
      simp
      omega
    | true =>
      have h := bounds true (meet s (check (xs.take (Scalars.width xs)) (ys.take (Scalars.width ys))))
        (xs.drop (Scalars.width xs)) (ys.drop (Scalars.width ys))
      simp at h ⊢
      omega
termination_by xs.length
decreasing_by rw [List.length_drop];omega

theorem laneBuffer (xs ys : Bytes) :
    (xs.take (Scalars.width xs)).length+(ys.take (Scalars.width ys)).length ≤ 8 := by
  have x : Scalars.width xs ≤ 4 := (range _).2
  have y : Scalars.width ys ≤ 4 := (range _).2
  rw [List.length_take,List.length_take]
  omega

end Mask

end RCompress.Brotli.Scalars
