import RCompress.Formats.Brotli.Segmentation.EffectCycle

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

/-- Only the final position of a complete Ferment unit can change.
    The byte operation needs neither another follower nor a tail load. -/
def edit (active : Bool) (span lane : Nat) (x : UInt8) :=
  if active && decide (lane+1 = span) then
    match span with
    | 1 => upper x
    | 2 => x ^^^ 32
    | 3 => x ^^^ 5
    | _ => x
  else x

theorem full {p : Bytes} {i : Nat} (inside : i < p.length) (bound : p.length ≤ 3) :
    (fermented p)[i]? = p[i]?.map (edit true p.length i) := by
  match p with
  | [] => contradiction
  | [x] =>
    have h : i = 0 := by simp at inside;omega
    subst i;rfl
  | [x,y] =>
    have h : i = 0 ∨ i = 1 := by simp at inside;omega
    rcases h with rfl|rfl <;> rfl
  | [x,y,z] =>
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by simp at inside;omega
    rcases h with rfl|rfl|rfl <;> rfl
  | _::_::_::_::_ => simp at bound

theorem touch {p : Bytes} {i : Nat} (ok : isolated .ferment p)
    (inside : i < p.length) (every first : Bool) :
    (emit .ferment every first p)[i]? =
      p[i]?.map (edit (first || every) (amount .ferment p) i) := by
  have high : amount .ferment p ≤ 3 := (sizes .ferment _).2.1
  have limit : p.length ≤ amount .ferment p := ok.2
  by_cases act : (first || every) = true
  · by_cases size : p.length = amount .ferment p
    · rw [emit,ite_eq_left (by simp [act,size]),act,← size]
      exact full inside (by omega)
    · have unused : edit (first || every) (amount .ferment p) i = id := by
        funext x
        simp [edit,show i+1 ≠ amount .ferment p by omega]
      rw [emit,ite_eq_right (by simp [size]),unused,Option.map_id];rfl
  · have muted : edit (first || every) (amount .ferment p) i = id := by
      funext x
      rw [Bool.eq_false_iff.mpr act];rfl
    rw [emit,ite_eq_right (by simp [act]),muted,Option.map_id];rfl

end Pieces

end Lane

end RCompress.Brotli.Segment
