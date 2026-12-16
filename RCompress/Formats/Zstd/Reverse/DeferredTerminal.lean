import RCompress.Formats.Zstd.Reverse.DeferredAccount
import RCompress.Formats.Zstd.Reverse.ChoiceTradeoffs
import RCompress.Formats.Zstd.Joint.ResidualSolver

namespace RCompress.Zstd.Backward.Deferred
open LZ Anchor RCompress.Zstd.Seq RCompress.Zstd.Joined

def explicitCost (ts : List Token) := offsetPrice (Search.Compare.raw ts)

def billed (last : Bool) : Token → Nat
  | .lit _ => 0
  | .copy d _ => charge last (d+3)

theorem ids (ts : List Token) (l k : Nat) :
    (Group.groups l ts).map Sequence.offset = (Group.groups k ts).map Sequence.offset := by
  induction ts generalizing l k with
  | nil => rfl
  | cons t ts ih => cases t with
    | lit => exact ih _ _
    | copy => rfl

theorem outgoing (t : Token) (ts : List Token) :
    explicitCost (t::ts) = billed (pending ts).isEmpty t + explicitCost ts := by
  cases t with
  | lit =>
    rw [billed,Nat.zero_add,explicitCost,explicitCost,Search.Compare.raw,Search.Compare.raw]
    simp only [Group.groups]
    rw [ids _ _ 0]
  | copy d k =>
    have len : (Search.Compare.raw ts).length = (asks 0 ts).length := by
      rw [Search.Compare.raw,List.length_map,Joined.count_eq,amount_eq]
    have mark : (asks 0 ts).isEmpty = (pending ts).isEmpty := by
      rw [terminal]
      apply Bool.eq_iff_iff.mpr
      rw [List.isEmpty_iff,← List.length_eq_zero_iff,amount_eq,beq_iff_eq]
    rw [← mark]
    exact Anchor.head _ _ _ len

theorem prepaid (s : Joined.Late) (t : Token) :
    billed s.done t ≤ (Joined.move s t).2 := by
  cases t with
  | lit => exact Nat.le_refl _
  | copy d k =>
    simp only [billed,Joined.move,Joined.takeMatch,charge,firstPrice]
    split <;> omega

theorem enough (u : Bool) (s : Stored.Compact.Position) (t : Token) :
    billed s.late.done t ≤ (Stored.Compact.act u t s).2 := by
  have bound := prepaid s.late t
  simp only [Stored.Compact.act]
  omega

end RCompress.Zstd.Backward.Deferred
