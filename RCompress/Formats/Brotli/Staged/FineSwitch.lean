import RCompress.Formats.Brotli.Staged.FineRuns

namespace RCompress.Brotli.Staged.Fine
open Wire Script

theorem small_ok : Models width 1 (ask .nat small) small := by
  apply read_ok
  intro v bs ok
  have := Limit.few (Grammar.run_append _ ok [])
  simp only [List.append_nil,List.length_nil] at *
  unfold width;omega

def amount (tree : Code) : Plan Nat := do
  let sym ← ask .nat tree.symbol
  ask .nat (band blockCounts blocks_ok sym)

theorem amount_ok {c : Code} (short : Limit.Short c 15) :
    Models width 2 (amount c) (blockCount c) := by
  rw [amount,blockCount]
  apply (symbol short).bind (m := 1)
  intro sym _ _
  apply read_ok
  intro i bs ok
  simpa only [List.append_nil,List.length_nil,width,Nat.add_zero] using
    Limit.bandSize (by decide +kernel : ∀ b ∈ blockCounts, b.width ≤ 24) (Grammar.run_append _ ok [])

def categoryReader : Plan Category := do
  let n ← ask .nat small
  if n = 1 then return {}
  let types ← tree (n+2)
  let counts ← tree 26
  let k ← amount counts
  return {size := n,codes := some ⟨types,counts⟩,remaining := k}

theorem category_ok : Models width 325 categoryReader category := by
  rw [categoryReader,category]
  apply small_ok.bind (m := 324)
  intro n _ num
  have bound := (small_bounds (Grammar.run_append _ num [])).2
  split
  · exact pure_ok _
  apply ((tree_ok (n := n+2) (by omega)).weaken (m := 277) (by omega)).bind (m := 47)
  intro types _ _
  apply (tree_ok (n := 26) (by decide)).bind (m := 2)
  intro counts _ got
  apply (amount_ok (Write.max_width got)).bind (m := 0)
  intro _ _ _;exact pure_ok _

def distance (p : Distances) : Plan Code := do
  let c ← tree p.alphabet
  if distanceBookOK p c then pure c else .bad

theorem distance_ok {p : Distances} (le : p.alphabet ≤ 1128) :
    Models width 1147 (distance p) (checked (prefixCode p.alphabet) (distanceBookOK p)) := by
  rw [distance,checked]
  apply ((tree_ok (n := p.alphabet) (by omega)).weaken (m := 1147) (by omega)).bind (m := 0)
  intro c _ _
  split
  · exact pure_ok _
  · exact bad_ok

end RCompress.Brotli.Staged.Fine
