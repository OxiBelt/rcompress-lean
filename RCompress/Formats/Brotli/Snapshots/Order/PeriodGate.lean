import RCompress.Formats.Brotli.Snapshots.Order.PageOffer

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

/-- A cheap lower bound may safely omit any further information about the row. -/
structure Filter where
  quote : Nat → Nat → Family → Nat
  sound : ∀ {n u : Nat} {f : Family} {o : List Nat}, f.Valid n → f.terminal.length ≤ 8*u →
    o.Perm (List.range n) → quote n u f ≤ f.price u o

def independent : Filter := ⟨estimate,fun a b c => optimistic a b c⟩
def zeroBound : Filter := ⟨fun _ _ _ => 0,fun _ _ _ => Nat.zero_le _⟩

inductive Event
  | outside
  | rejected
  | tried (a : Offer)
  deriving Repr, BEq

def live (u len : Nat) := 0 < u ∧ 8*u < len
instance (u len : Nat) : Decidable (live u len) := by unfold live;infer_instance

@[noinline] def check (h : Filter) (v : Policy) (n : Nat) (xs : List Nat) (u limit : Nat) :=
  if live u xs.length then
    let f := family u xs
    if limit ≤ h.quote n u f then Event.rejected
    else Event.tried (assess v n u f)
  else Event.outside

def Event.keep (a : Proposal) : Event → Proposal
  | .tried b => prefer a b.row
  | _ => a

theorem reduces (a : Proposal) (e : Event) : (e.keep a).bytes ≤ a.bytes := by
  cases e with
  | outside | rejected => exact Nat.le_refl _
  | tried b => rw [Event.keep,minimum];exact Nat.min_le_left ..

variable {n u : Nat} {xs : List Nat} {a : Proposal}

theorem progress (h : Filter) (v : Policy) (s : Scope n xs) (u : Nat)
    (ok : a.Accurate n xs) :
    let b := (check h v n xs u a.bytes).keep a
    b.Accurate n xs ∧ (b.unit = a.unit ∨ b.unit = u) := by
  simp only [check]
  split
  next active =>
    split
    · exact ⟨ok,.inl rfl⟩
    · have good := prices v s active.1
      refine ⟨both ok good.accurate,?_⟩
      rw [Event.keep]
      rcases oldOrNew a (assess v n u (family u xs)).row with ha|hb
      · exact .inl (congrArg Proposal.unit ha)
      · exact .inr ((congrArg Proposal.unit hb).trans good.period)
  next => exact ⟨ok,.inl rfl⟩

theorem competes (h : Filter) (v : Policy) (s : Scope n xs) (active : live u xs.length)
    (a : Proposal) {other : List Nat} (legal : other.Perm (List.range n)) :
    ((check h v n xs u a.bytes).keep a).bytes ≤ Page.Ends.quote u (rank other xs) := by
  have pos := active.1
  simp only [check,ite_eq_left active]
  split
  next reject =>
    have le := h.sound (valid pos s.valid) (short u xs) legal
    rw [Page.Ends.quote,ite_eq_right (Nat.ne_of_gt pos),bill pos]
    exact Nat.le_trans reject le
  next =>
    rw [Event.keep,minimum]
    exact Nat.le_trans (Nat.min_le_right ..) ((prices v s pos).best _ legal)

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
