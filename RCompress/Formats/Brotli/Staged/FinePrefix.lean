import RCompress.Formats.Brotli.Staged.FineFields

namespace RCompress.Brotli.Staged.Fine
open Wire Script Run

def smalls : Nat → Nat → Plan (List Nat)
  | 0, _ => pure []
  | count+1, space => do
    if space = 0 then return []
    let x ← ask .nat smallWidth
    let size := cost 5 x
    if space < size then .bad else
      let tail ← smalls count (space-size)
      return x :: tail

theorem little : Models width 1 (ask .nat smallWidth) smallWidth := by
  apply read_ok
  intro v bs ok
  obtain ⟨lo,eq⟩ := small_exact (Grammar.run_append _ ok [])
  rw [List.append_nil,List.append_nil] at eq
  rw [eq]
  exact Nat.le_trans (Limit.per (Nat.lt_succ_of_le lo)).1 (by decide)

theorem smalls_ok (n s : Nat) : Models width n (smalls n s) (clLengths n s) := by
  induction n generalizing s with
  | zero => exact pure_ok _
  | succ n ih =>
    rw [smalls,clLengths];split
    · exact pure_ok _
    apply little.bind (m := n)
    intro x _ _
    dsimp only;split
    · exact bad_ok
    · have model := (ih (s-cost 5 x)).bind (m := 0)
        (f := fun xs => pure (x::xs)) (h := fun xs => pure (x::xs)) (fun _ _ _ => pure_ok _)
      rwa [Nat.zero_add] at model

def aux (skip : Nat) : Plan Code := do
  let entries ← smalls (18-skip) 32
  fromOption (buildCL skip entries)

theorem aux_ok (skip : Nat) : Models width 18 (aux skip) (lengthCode skip) := by
  rw [aux,lengthCode]
  apply ((smalls_ok _ _).weaken (m := 18) (by omega)).bind (m := 0)
  intro xs _ _;exact maybe _

theorem five {i : Nat} {c : Code} {bs : Bits} (ok : (lengthCode i).accepts c bs) :
    Limit.Short c 5 := by
  obtain ⟨_,_,_,built,_⟩ := length_inverse (Grammar.run_append _ ok [])
  unfold buildCL at built;dsimp only at built
  split at built
  · split at built
    · cases built;intro _;exact Nat.zero_le _
    · contradiction
  obtain ⟨fit,_,eq⟩ := complete_inv built
  rw [eq];exact size_cap fit

def longBook (n skip : Nat) : Plan Code := do
  let c ← aux skip
  let ws ← loop c {} 32768 n []
  fromOption (complete 15 ws)

theorem long_ok (n skip : Nat) : Models width (n+18) (longBook n skip) (complex n skip) := by
  rw [longBook,complex]
  apply (aux_ok skip).bind
  intro c _ accepted
  apply Models.weaken (k := 0+n) _ (by omega)
  apply (lengths_ok (five accepted)).bind (m := 0)
  intro ws _ _;exact maybe _

def tree (n : Nat) : Plan Code := do
  let mode ← ask .nat (Grammar.field 2)
  if mode = 1 then shortBook n else longBook n mode

theorem tree_ok {n : Nat} (small : n ≤ 2048) :
    Models width (n+19) (tree n) (prefixCode n) := by
  rw [tree,prefixCode]
  apply (one (by decide : 2 ≤ width)).bind (m := n+18)
  intro mode _ _
  split
  · exact (short_ok small).weaken (by omega)
  · exact long_ok _ _

end RCompress.Brotli.Staged.Fine
