import RCompress.Formats.Zstd.MoveFrame

namespace RCompress.Zstd.Retarget.Fused
open LZ SplitReplay

/-- Use the resolved repeat triple once for both the rolling copy
    and the resource inversion. -/
def capture (src : Sources) (r : Repeats) (s : Tape) (written : Nat)
    (pool : Bytes) (limit : Nat) (acc : Need) : List Sequence → Option (Tape × Repeats × Need)
  | [] => if pool.length ≤ limit then some (s.append pool,r,acc) else none
  | q :: qs => do
    let next ← resolve r q.literals q.offset
    let front := pool.take q.literals
    let used := q.literals + q.length
    if sized q ∧ front.length = q.literals ∧
        src.access (written+q.literals) next.first ∧ 0 < next.first ∧
        next.first ≤ src.dict.size + written + front.length ∧ used ≤ limit then
      let data := fetch (s.append front) src.dict (written+q.literals) next.first q.length
      let nextNeed := acc.join (.atMatch (written+q.literals) next.first)
      capture src next data (written+used) (pool.drop q.literals) (limit-used) nextNeed qs
    else none

theorem capture_eq (src : Sources) (r : Repeats) (s : Tape) (p : Nat) (pool : Bytes)
    (k : Nat) (acc : Need) (qs : List Sequence) (count : Nat) :
    capture src r s p pool k acc qs =
      (do let (out,t) ← loop src r s p pool k qs
          let a ← Footprint.sweep p r pool.length acc count qs
          return (out,t,a.need)) := by
  induction qs generalizing r s p pool k acc count with
  | nil => rw [capture,loop]; split <;> rfl
  | cons q qs ih =>
    rw [capture,loop,Footprint.sweep]
    cases e : resolve r q.literals q.offset with
    | none => rfl
    | some next =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      next guard =>
        have enough : q.literals ≤ pool.length := by
          have := guard.2.1
          rw [List.length_take] at this; omega
        rw [ih _ _ _ _ _ _ (count+q.literals+q.length)]
        simp only [guard.1,enough,guard.2.2.2.1,and_self,↓reduceIte,List.length_drop,
          Nat.add_assoc,Option.bind_eq_bind]
      next => rfl

end RCompress.Zstd.Retarget.Fused
