import RCompress.Formats.Brotli.Snapshots.Order.OptimalRow
import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

/-- A factorial specification pricing complete physical fields, independent of page rewards. -/
def emitted (u : Nat) (xs order : List Nat) :=
  (Page.Ends.build u (rank order xs)).bytes

def brute (n u : Nat) (xs : List Nat) : List Nat :=
  (alternatives n).minOn (emitted u xs) (existsOrder n)

theorem truth (n u : Nat) (xs : List Nat) :
    (brute n u xs).Perm (List.range n) ∧ ∀ x, x.Perm (List.range n) →
      emitted u xs (brute n u xs) ≤ emitted u xs x :=
  ⟨offered.mp List.minOn_mem,fun _ h => List.apply_minOn_le_of_mem (offered.mpr h)⟩

variable {n u : Nat} {xs : List Nat} {v : Policy} {result : Result}

theorem sameBytes (ok : xs ⊆ List.range n) (got : orderFor v n u xs = some result) :
    emitted u xs result.order = emitted u xs (brute n u xs) := by
  obtain ⟨perm,win⟩ := truth n u xs
  exact Nat.le_antisymm (encoded ok got _ perm) (win _ (sound ok got).2.1)

theorem fallbackTest (ok : xs ⊆ List.range n) (got : orderFor v n u xs = some result) :
    emitted u xs result.order ≤ (Page.Ends.build u xs).bytes := by
  have low := encoded ok got _ (List.Perm.refl (List.range n))
  have keep : rank (List.range n) xs = xs := by
    unfold rank
    apply Eq.trans _ (List.map_id (l := xs))
    apply List.map_congr_left
    intro x h
    have lt := List.mem_range.mp (ok h)
    have eq := (List.nodup_range (n := n)).idxOf_getElem x (by simpa)
    rw [List.getElem_range] at eq
    exact eq
  rwa [keep] at low

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
