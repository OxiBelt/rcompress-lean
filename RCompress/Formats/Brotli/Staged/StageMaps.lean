import RCompress.Formats.Brotli.Staged.StageRuns

namespace RCompress.Brotli.Staged
open Wire Wire.Script

variable {flag : Bool} {t n : Nat}

theorem rle_ok : Models (width flag) 1 (ask .nat mapRLE) mapRLE := by
  apply read_ok
  intro i bits accepted
  have := (Limit.rle (Grammar.run_append _ accepted [])).2
  have := floor flag
  simp only [List.append_nil,List.length_nil] at *;omega

theorem bit_ok : Models (width flag) 1 (ask .bit Grammar.bit) Grammar.bit := by
  apply read_ok
  intro i bits accepted
  have := Limit.bit (Grammar.run_append _ accepted [])
  have := floor flag
  simp only [List.append_nil,List.length_nil] at *;omega

def fromOption {α : Type} : Option α → Plan α
  | some x => .done x
  | none => .bad

theorem option_ok {α : Type} (o : Option α) :
    Models (width flag) 0 (fromOption o) (Grammar.requireSome o) := by
  cases o
  · exact bad_ok
  · exact pure_ok _

def map (n t : Nat) : Plan (Array Nat) := do
  if t = 1 then return Array.replicate n 0
  let rle ← ask .nat mapRLE
  let tree ← ask .book (prefixCode (t+rle))
  let runs ← gather tree rle n []
  let decoded ← if ← ask .bit Grammar.bit then fromOption (MTF.replay (List.range t) runs)
    else pure (MTF.expand runs)
  if decoded.length = n ∧ covers t decoded then return decoded.toArray
  else .bad

theorem map_ok (lo : 1 ≤ t) (hi : t ≤ 256) :
    Models (width flag) (n+3) (map n t) (contextMap n t) := by
  rw [map,contextMap];split
  · exact pure_ok _
  apply rle_ok.bind (m := n+2)
  intro rle _ got
  have small := (Limit.rle (Grammar.run_append _ got [])).1
  apply (book (by omega) (by omega)).bind (m := n+1)
  intro tree _ treeOk
  have short := Write.max_width treeOk
  rw [Nat.add_comm n 1]
  apply (runs_ok short small).bind (m := 1)
  intro runs _ _
  apply bit_ok.bind (m := 0)
  intro move _ _
  dsimp only;split
  · apply (option_ok _).bind (m := 0)
    intro decoded _ _
    split
    · exact pure_ok _
    · exact bad_ok
  · apply (pure_ok _).bind (k := 0) (m := 0)
    intro decoded _ _
    split
    · exact pure_ok _
    · exact bad_ok

end RCompress.Brotli.Staged
