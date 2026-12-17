import RCompress.Formats.Shared.Masks.InspectionRange

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

namespace Inspect

inductive Path where
  | direct
  | grouped
  deriving BEq,Repr,DecidableEq

def bill (shared extra tax : Nat) : Path → Nat
  | .direct => shared+extra
  | .grouped => shared+tax

def regret (extra tax : Nat) : Path → Nat
  | .direct => extra-tax
  | .grouped => tax-extra

theorem excess (shared extra tax : Nat) (p : Path) :
    bill shared extra tax p =
      min (bill shared extra tax .direct) (bill shared extra tax .grouped) + regret extra tax p := by
  cases p <;> simp only [bill,regret] <;> omega

def worst (lo hi tax : Nat) : Path → Nat
  | .direct => hi-tax
  | .grouped => tax-lo

def choose (lo hi tax : Nat) :=
  if hi-tax ≤ tax-lo then Path.direct else Path.grouped

theorem exactWorst {lo hi : Nat} (ok : lo ≤ hi) (tax : Nat) (p : Path) :
    (∀ x, lo ≤ x → x ≤ hi → regret x tax p ≤ worst lo hi tax p) ∧
      (∃ x, lo ≤ x ∧ x ≤ hi ∧ regret x tax p = worst lo hi tax p) := by
  cases p with
  | direct => exact ⟨fun _ _ h => Nat.sub_le_sub_right h _,hi,ok,Nat.le_refl _,rfl⟩
  | grouped => exact ⟨fun _ h _ => Nat.sub_le_sub_left h _,lo,Nat.le_refl _,ok,rfl⟩

theorem minimax (lo hi tax : Nat) (p : Path) :
    worst lo hi tax (choose lo hi tax) ≤ worst lo hi tax p := by
  unfold choose
  split <;> cases p <;> simp only [worst] <;> omega

def select (l : Library) (bs : List Binding) (used : Array Nat) (tax : Nat) :=
  choose (forecast l bs used (low l)) (forecast l bs used (high l)) tax

theorem guarantee (l : Library) (bs : List Binding) (tax : Nat) (p : Path) :
    let used := marks l bs
    let lo := forecast l bs used (low l)
    let hi := forecast l bs used (high l)
    regret (saved (tests l) (bs.map l.index)) tax (select l bs used tax) ≤ worst lo hi tax p := by
  obtain ⟨a,b⟩ := bounds l bs
  exact Nat.le_trans ((exactWorst (Nat.le_trans a b) tax _).1 _ a b) (minimax _ _ tax p)

def dispatch (policy : Policy) (tax : Nat) : Plan := fun l bs =>
  let used := marks l bs
  match select l bs used tax with
  | .direct => filtered policy l bs
  | .grouped =>
    let a := (Array.range l.arity).map fun i =>
      if 0 < used[i]?.getD 0 then (l.group i).any fullWord else false
    requests l (fun i b => if a[l.index b]?.getD false then policy i b else 0) bs

theorem dispatchEq (policy : Policy) (tax : Nat) : dispatch policy tax = filtered policy := by
  funext l bs
  dsimp only [dispatch]
  split
  · rfl
  · exact congrFun (congrFun (indexedEq policy) l) bs

end Inspect

end RCompress.Shared.Masks
