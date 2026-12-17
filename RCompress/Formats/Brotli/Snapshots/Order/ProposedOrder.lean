import RCompress.Formats.Brotli.Snapshots.Order.PageMinimum

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

structure Scope (n : Nat) (xs : List Nat) : Prop where
  valid : xs ⊆ List.range n
  labels : n ≤ 16
  rows : xs.length ≤ 32768

structure Proposal where
  unit : Nat
  order : List Nat
  bytes : Nat
  deriving BEq, Repr

def Proposal.Accurate (n : Nat) (xs : List Nat) (a : Proposal) :=
  a.order.Perm (List.range n) ∧ a.bytes = Page.Ends.quote a.unit (rank a.order xs)

def plain (n : Nat) (xs : List Nat) : Proposal := ⟨0,List.range n,Page.charge xs⟩

theorem identityOrder {n : Nat} {xs : List Nat} (ok : xs ⊆ List.range n) :
    rank (List.range n) xs = xs := by
  unfold rank
  apply Eq.trans _ (List.map_id (l := xs))
  apply List.map_congr_left
  intro x h
  have lt := List.mem_range.mp (ok h)
  have eq := (List.nodup_range (n := n)).idxOf_getElem x (by simpa)
  rw [List.getElem_range] at eq
  exact eq

theorem start {n : Nat} {xs : List Nat} (ok : xs ⊆ List.range n) :
    (plain n xs).Accurate n xs :=
  ⟨List.Perm.refl _,by simp [plain,Page.Ends.quote,identityOrder ok]⟩

def prefer (a b : Proposal) := if b.bytes < a.bytes then b else a

theorem minimum (a b : Proposal) : (prefer a b).bytes = min a.bytes b.bytes := by
  rw [prefer];split <;> omega

theorem oldOrNew (a b : Proposal) : prefer a b = a ∨ prefer a b = b := by
  rw [prefer];split <;> simp

theorem stable {a b : Proposal} (le : a.bytes ≤ b.bytes) : prefer a b = a := by
  rw [prefer,ite_eq_right (Nat.not_lt.mpr le)]

theorem both {n : Nat} {xs : List Nat} {a b : Proposal}
    (h : a.Accurate n xs) (k : b.Accurate n xs) : (prefer a b).Accurate n xs := by
  rcases oldOrNew a b with e|e
  · rwa [e]
  · rwa [e]

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
