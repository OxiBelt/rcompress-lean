import RCompress.Formats.Brotli.Staged.FinePrefix

namespace RCompress.Brotli.Staged.Fine
open Wire Script

variable {n m : Nat} {c : Code}

theorem symbol (short : Limit.Short c 15) :
    Models width 1 (ask .nat c.symbol) c.symbol := by
  apply read_ok
  intro v bs ok
  have := Limit.word short (Grammar.run_append _ ok [])
  simp only [List.append_nil,List.length_nil] at *
  unfold width;omega

def readRun (c : Code) (m : Nat) : Plan (Nat × Nat) := do
  let s ← ask .nat c.symbol
  if s = 0 then return (0,1)
  if s ≤ m then
    let extra ← ask .nat (Grammar.field s)
    return (0,2^s+extra)
  else return (s-m,1)

theorem readRun_ok (short : Limit.Short c 15) (maxRun : m ≤ 16) :
    Models width 2 (readRun c m) (mapRun c m) := by
  rw [readRun,mapRun]
  apply (symbol short).bind (m := 1)
  intro s _ _
  split
  · exact pure_ok _
  split
  next lo =>
    apply (one (Nat.le_trans lo (Nat.le_trans maxRun (by decide)))).bind (m := 0)
    intro x _ _;exact pure_ok _
  · exact pure_ok _

def context := mapWith tree readRun

theorem context_ok {t : Nat} (lo : 1 ≤ t) (hi : t ≤ 256) :
    Models width (1+2*n+291+1) (context n t) (contextMap n t) := by
  apply mapWith_ok (by decide) _ _ lo hi
  · intro i _ small
    exact (tree_ok (n := i) (by omega)).weaken (by omega)
  · exact fun _ _ => readRun_ok

end RCompress.Brotli.Staged.Fine
