import RCompress.Formats.Zstd.Joint.PricePrepend
import RCompress.Formats.Zstd.Joint.ResidualSpace
import RCompress.Spec.ZstdEntry

namespace RCompress.Zstd.Joined.Stored.Compact.Box
open LZ LZ.Wave LZ.Wave.Joint RCompress.Zstd.Quotient

structure Ready (u : Bool) (i : Nat) (x : Ledger) : Prop where
  shape : Aligned u i x
  state : (x.state.late.resolve 0).1.Valid

variable {u : Bool} {a : Graph} {i w cap : Nat} {x y : Entry} {t : Token}

theorem ready (ok : BitPath.Live a) (lim : a.limits = Group.limits)
    (within : i ≤ a.input.size) (live : Viable (tariff u a.input.size).tariff a w cap i x) :
    Ready u i x.code := by
  have exact := (aligned lim within live).1
  have state := BitPath.state ok (Nat.zero_le _) live.1
  rw [BitPath.key,Joined.exact] at state
  refine ⟨?_,?_⟩
  · rw [Aligned,exact];exact ⟨rfl,_,_,rfl⟩
  · rw [exact];exact state

theorem after (ok : BitPath.Live a) (edge : a.Allowed i t)
    {v z : Ledger} (one : Ready u (i+t.size) v) (two : Ready u (i+t.size) z)
    (old : Lower u (i+t.size) v z) :
    Lower u i (extend u t v) (extend u t z) := by
  cases t with
  | lit x =>
    refine ⟨?_,?_⟩
    · exact (stays _).trans (old.1.trans (stays _).symm)
    intro l hl c hc p hp
    rw [prepend_literal one.shape hl hc,prepend_literal two.shape hl hc]
    apply add_ok
    exact old.2 _ (Nat.succ_le_succ hl) _ (by simp only [Token.size];omega)
      _ (Nat.succ_le_succ hp)
  | copy d n =>
    have long : 3 ≤ n := Nat.le_trans ok.long (edge_copy.mp edge.1).1.2.2.1
    refine ⟨rfl,?_⟩
    intro l hl c hc p hp
    apply lifted one.shape two.shape one.state two.state long (BitPath.active ok hp edge)
      hl hc old.1
    exact old.2 _ (by simp only [Token.size];omega) _ (by simp only [Token.size];omega)
      _ (Nat.zero_le _)

theorem cheaper (ok : BitPath.Live a) (lim : a.limits = Group.limits)
    (edge : a.Allowed i t)
    (one : Viable (tariff u a.input.size).tariff a w cap (i+t.size) x)
    (two : Viable (tariff u a.input.size).tariff a w cap (i+t.size) y)
    (old : Lower u (i+t.size) x.code y.code) :
    Lower u i (extend u t x.code) (extend u t y.code) :=
  after ok edge (ready ok lim edge.1.move.2 one) (ready ok lim edge.1.move.2 two) old

end RCompress.Zstd.Joined.Stored.Compact.Box
