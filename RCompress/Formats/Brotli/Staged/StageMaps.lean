import RCompress.Formats.Brotli.Staged.StageRuns

namespace RCompress.Brotli.Staged
open Wire Wire.Script

variable {flag : Bool} {t n w : Nat}

theorem rle_ok (room : 5 ≤ w) : Models w 1 (ask .nat mapRLE) mapRLE := by
  apply read_ok
  intro i bits accepted
  have := (Limit.rle (Grammar.run_append _ accepted [])).2
  simp only [List.append_nil,List.length_nil] at *;omega

theorem bit_ok (room : 1 ≤ w) : Models w 1 (ask .bit Grammar.bit) Grammar.bit := by
  apply read_ok
  intro i bits accepted
  have := Limit.bit (Grammar.run_append _ accepted [])
  simp only [List.append_nil,List.length_nil] at *;omega

def fromOption {α : Type} : Option α → Plan α
  | some x => .done x
  | none => .bad

theorem option_ok {α : Type} (o : Option α) :
    Models w 0 (fromOption o) (Grammar.requireSome o) := by
  cases o
  · exact bad_ok
  · exact pure_ok _

def mapWith (prefixReader : Nat → Plan Code) (piece : Code → Nat → Plan (Nat × Nat))
    (n t : Nat) : Plan (Array Nat) := do
  if t = 1 then return Array.replicate n 0
  let rle ← ask .nat mapRLE
  let tree ← prefixReader (t+rle)
  let runs ← span (piece tree rle) n []
  let decoded ← if ← ask .bit Grammar.bit then fromOption (MTF.replay (List.range t) runs)
    else pure (MTF.expand runs)
  if decoded.length = n ∧ covers t decoded then return decoded.toArray
  else .bad

theorem mapWith_ok {prefixReader : Nat → Plan Code} {piece : Code → Nat → Plan (Nat × Nat)}
    {a b : Nat} (room : 5 ≤ w)
    (books : ∀ i, 1 ≤ i → i ≤ 272 → Models w a (prefixReader i) (prefixCode i))
    (step : ∀ c r, Limit.Short c 15 → r ≤ 16 → Models w b (piece c r) (mapRun c r))
    (lo : 1 ≤ t) (hi : t ≤ 256) :
    Models w (1+b*n+a+1) (mapWith prefixReader piece n t) (contextMap n t) := by
  rw [mapWith,contextMap];split
  · exact pure_ok _
  apply (rle_ok room).bind (m := 1+b*n+a)
  intro rle _ got
  have small := (Limit.rle (Grammar.run_append _ got [])).1
  apply (books (t+rle) (by omega) (by omega)).bind (m := 1+b*n)
  intro tree _ treeOk
  have short := Write.max_width treeOk
  apply (records (step _ _ short small)).bind (m := 1)
  intro runs _ _
  apply (bit_ok (by omega)).bind (m := 0)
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

def map := mapWith (fun i => ask .book (prefixCode i)) (fun c r => ask .run (mapRun c r))

theorem map_ok (lo : 1 ≤ t) (hi : t ≤ 256) :
    Models (width flag) (n+3) (map n t) (contextMap n t) := by
  have fee : n+3 = 1+1*n+1+1 := by omega
  rw [fee]
  apply mapWith_ok (by have := floor flag;omega) _ _ lo hi
  · intro i pos small;exact book pos (by omega)
  · intro c r bound valid;exact runAtom bound valid

end RCompress.Brotli.Staged
