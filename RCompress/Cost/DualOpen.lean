import RCompress.Cost.DualSplit
import RCompress.Spec.HoleEarly

namespace RCompress.Brotli.Run.Dual
open PrefixCode Wire

def mandatory (d : Nat) := 0 < d && d != 8

def left (ws : List Nat) := if 1 ∈ ws ∨ 2 ∈ ws then 0 else if 3 ∈ ws then 2 else 3

def right (ws : List Nat) :=
  (((ws.filter mandatory).map (fun d => clOrder.idxOf d + 1)).max?).getD 0

def span (ws : List Nat) := right ws - left ws

variable {ws es : List Nat} {s : Nat} {t : Repetition} {ops : List Op} {a : Alphabet}

theorem required_span (fit : ∀ d ∈ ws, d ≤ 15) (skip : s ∈ Aux.skips)
    (done : Expands {} ops ws t) (on : Supported (.regular a) ops)
    (built : complete 5 (placeLengths (List.replicate s 0 ++ es)) = some (.regular a)) :
    span ws ≤ es.length := by
  have position (d : Nat) (hit : d ∈ ws) (essential : mandatory d) :
      s ≤ clOrder.idxOf d ∧ clOrder.idxOf d < s+es.length := by
    simp [mandatory] at essential
    have appears := Write.Hole.literal_needed done hit essential.1 essential.2
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp appears
    obtain ⟨_,_,eq⟩ := complete_inv built
    cases eq
    exact Write.Hole.has_field (s := s) (es := es) (d := x.symbol) (on _ mem)
      (by have := fit _ hit;omega)
  have cap := Aux.skip_size skip
  have start : s ≤ left ws := by
    rw [left]
    split
    next early =>
      simp [Aux.skips] at skip
      rcases early with lo|lo
      · have le : s ≤ 0 := (position 1 lo (by decide)).1
        exact le
      · have le : s ≤ 1 := (position 2 lo (by decide)).1
        omega
    next =>
      split
      next three => exact (position 3 three (by decide)).1
      next => exact cap
  have endAt : right ws ≤ s+es.length := by
    unfold right
    cases hi : ((ws.filter mandatory).map (fun d => clOrder.idxOf d + 1)).max? with
    | some j =>
      obtain ⟨d,mem,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp hi).1
      obtain ⟨hit,yes⟩ := List.mem_filter.mp mem
      exact (position _ hit yes).2
    | none => exact Nat.zero_le _
  unfold span;omega

end RCompress.Brotli.Run.Dual
