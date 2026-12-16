import RCompress.Formats.Zstd.Reverse.DeferredCopy

namespace RCompress.Zstd.Backward.Deferred
open Anchor

def Result.pending : Result → Option Entry
  | .paid _ => none
  | .waiting y => some y

def Result.settled : Result → Nat
  | .paid n => n
  | .waiting _ => 0

theorem Result.price (z : Result) (r : Repeats) (l : Nat) :
    z.settled + ((z.pending.map (fun y => y.pay r l)).getD 0) = z.cost r l := by
  cases z <;> simp [settled,pending,cost]

namespace Entry
variable {x y : Entry} {d : Nat}

theorem survives (ok : x.Valid) :
    (x.update d).pending.isSome ↔ d ≠ x.target ∧ (x.prior.level < 2 ∨ x.prior.has d) := by
  obtain ⟨p,t,pos,last⟩ := x
  cases p <;> simp only [Valid,Prior.has,Prior.level,update,Prior.valid] at * <;>
    split <;> simp [Result.pending] <;> grind

theorem kept (ok : x.Valid) (hit : (x.update d).pending = some y) :
    y.Valid ∧ y.target = x.target ∧ y.last = x.last ∧ y.positive = x.positive ∧
      ∀ z, y.prior.has z ↔ z = d ∨ x.prior.has z := by
  have ne := (survives ok).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩) |>.1
  by_cases seen : x.prior.has d
  · rw [update,ite_eq_left seen,Result.pending,Option.some.injEq] at hit
    subst y
    exact ⟨ok,rfl,rfl,rfl,fun z => ⟨Or.inr,by rintro (rfl|other) <;> assumption⟩⟩
  obtain ⟨p,t,pos,last⟩ := x
  cases p <;> simp only [Valid,Prior.has,Prior.valid] at ok seen <;>
    simp only [update,ne,Prior.has,seen,ite_false,Result.pending,Option.some.injEq] at hit <;>
    try contradiction
  all_goals subst y; simp [Valid,Prior.valid,Prior.has] at *;grind

theorem target_paid {x : Entry} (ok : x.Valid) :
    (x.update x.target).pending = none := by
  cases h : (x.update x.target).pending with
  | none => rfl
  | some y =>
    have := (survives ok).mp (Option.isSome_iff_exists.mpr ⟨y,h⟩)
    exact (this.1 rfl).elim

end Entry
end RCompress.Zstd.Backward.Deferred
