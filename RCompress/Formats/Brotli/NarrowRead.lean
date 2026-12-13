import RCompress.Spec.NarrowCoding
import RCompress.Formats.Brotli.Resume.Finish

namespace RCompress.Brotli.Narrow
open Wire Resume

/-- Restrictions are on stage transitions. An unused but active
    symbol on entry to a block still has to pass the distance test. -/
def permits : Stage → Stage → Prop
  | .start .., .head e _ => e.window ≤ 2^30-16
  | .payload _ _ _ (.coded _), .body _ _ _ c _ _ => Safe c
  | _,_ => True

def next (s : Stage) (bs : Bits) : Option (Stage × Bits) :=
  match s with
  | .start ctx src ext => do
    let (w,r) ← (window ext).run bs
    if w.bits ≤ 30 then some (.head (environment ctx src w) {},r) else none
  | .payload e h last (.coded n) =>
    ((Bounded.codingAt 31 e.large).run bs).map fun ((s,c),r) => (.body e h last c s n,r)
  | _ => Resume.read s bs

theorem cap (w : Window) : w.size ≤ 2^30-16 ↔ w.bits ≤ 30 := by
  unfold Window.size
  by_cases small : w.bits ≤ 30
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 31 ≤ w.bits by omega)
    omega

variable {s t : Stage} {bs rest : Bits}

theorem next_iff : next s bs = some (t,rest) ↔ Resume.read s bs = some (t,rest) ∧ permits s t := by
  cases s with
  | start ctx src ext =>
    rw [next,Resume.read,Resume.readAt] <;> try solve | simp
    cases head : (window ext).run bs with
    | none => simp
    | some pair =>
      obtain ⟨w,tail⟩ := pair
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq]
      constructor
      · intro found
        split at found
        next small => cases found;exact ⟨⟨rfl,rfl⟩,(cap w).mpr small⟩
        next => contradiction
      · rintro ⟨⟨rfl,rfl⟩,fits⟩
        rw [ite_eq_left ((cap w).mp fits)]
  | payload e h last kind =>
    cases kind with
    | coded n =>
      rw [next,Resume.read,Resume.readAt] <;> try solve | simp
      constructor
      · intro found
        obtain ⟨⟨⟨cat,code⟩,tail⟩,yes,eq⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨full,safe⟩ := (coding_iff ..).mp yes
        cases eq
        exact ⟨Option.map_eq_some_iff.mpr ⟨_,full,rfl⟩,safe⟩
      · rintro ⟨yes,safe⟩
        obtain ⟨⟨⟨cat,code⟩,tail⟩,full,eq⟩ := Option.map_eq_some_iff.mp yes
        cases eq
        exact Option.map_eq_some_iff.mpr ⟨_,(coding_iff ..).mpr ⟨full,safe⟩,rfl⟩
    | done | metadata | raw => simp only [next,permits,and_true]
  | head | body | done => simp only [next,permits,and_true]

end RCompress.Brotli.Narrow
