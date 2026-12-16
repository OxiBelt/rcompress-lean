import RCompress.Formats.Zstd.Joint.PendingPrices
import RCompress.Formats.Zstd.Joint.ExplicitOffers

namespace RCompress.Zstd.Joined.Pending
open LZ LZ.Wave RCompress.Zstd.Quotient

abbrev Entry := Joint.Row Late Unit

def order (i : Nat) : Preference Entry where
  le x y := Cheaper i x.code y.code ∧ Direct.Back.Better x.back y.back
  dec x y := by
    letI : Decidable (Cheaper i x.code y.code) := decidable_of_iff _ test_iff
    infer_instance
  refl x := ⟨.refl _ _,.refl _⟩
  trans x y := ⟨x.1.trans y.1,x.2.trans y.2⟩

variable {a : Graph} {t : Token} {w cap i : Nat} {x y : Entry}
    {o : Joint.Offer Late Unit}

theorem prepend (valid : BitPath.Live a) (edge : a.Allowed i t)
    (one : Joint.Viable machine.tariff a w cap (i+t.size) x)
    (two : Joint.Viable machine.tariff a w cap (i+t.size) y)
    (old : Cheaper (i+t.size) x.code y.code)
    (left : o ∈ machine.tariff.offers t x.code.state)
    {r : Joint.Offer Late Unit} (right : r ∈ machine.tariff.offers t y.code.state) :
    Cheaper i (Joint.Tariff.prepend x.code o) (Joint.Tariff.prepend y.code r) := by
  have X := one.2.2.1
  have Y := two.2.2.1
  have ⟨same,low⟩ := (key X Y).mp old
  apply (key (Joint.Tariff.Encodes.cons X left) (Joint.Tariff.Encodes.cons Y right)).mpr
  cases t with
  | lit b =>
    refine ⟨?_,?_⟩
    · change BitPath.Used 1 x.tokens ↔ BitPath.Used 1 y.tokens
      rw [used X,used Y,old.1]
    · intro p limit
      rw [BitPath.key_literal,BitPath.key_literal]
      exact low _ (Nat.succ_le_succ limit)
  | copy d n =>
    refine ⟨by simp [BitPath.Used,Group.groups],?_⟩
    intro p pre
    by_cases actual : BitPath.Used 0 x.tokens
    · rw [BitPath.key_match actual,BitPath.key_match (same.mp actual)]
      exact Label.push_monotone (BitPath.state valid (Nat.zero_le _) one.1)
        (BitPath.state valid (Nat.zero_le _) two.1)
        (BitPath.active valid pre edge) (low _ (Nat.zero_le _))
    · rw [BitPath.no_copy one.1 actual,BitPath.no_copy two.1 (mt same.mpr actual)]
      exact Label.le.refl _

end RCompress.Zstd.Joined.Pending

namespace RCompress.Zstd.Joined.Pending
open LZ LZ.Wave RCompress.Zstd.Quotient

variable {a : Graph} {t : Token} {w cap i : Nat} {x y : Entry}

theorem lift (valid : BitPath.Live a) (wide : 0 < w) (edge : a.Allowed i t)
    (one : Joint.Viable machine.tariff a w cap (i+t.size) x)
    (two : Joint.Viable machine.tariff a w cap (i+t.size) y)
    (old : (order (i+t.size)).le x y)
    {r : Joint.Offer Late Unit} (right : r ∈ machine.tariff.offers t y.code.state) :
    ∃ o ∈ machine.tariff.offers t x.code.state,
      (order i).le (Joint.Row.prepend w cap t x o) (Joint.Row.prepend w cap t y r) := by
  have left : (machine.tariff.offers t x.code.state).head? =
      some ⟨(machine.next t x.code.state).1,(),(machine.next t x.code.state).2⟩ := rfl
  have mem := List.mem_of_mem_head? left
  exact ⟨_,mem,prepend valid edge one two old.1 mem right,
    Direct.Back.safer old.2 (one.good wide) (two.good wide) edge.1 cap⟩

theorem same_state (low : Joint.Row.le x y) (i : Nat) : (order i).le x y :=
  ⟨original low.1 low.2.1 i,low.2.2⟩

theorem close (low : (order i).le x y) :
    Joint.Under (x.code.bits+endCharge x.code.state,x.back.price)
      (y.code.bits+endCharge y.code.state,y.back.price) :=
  ⟨Cheaper.initial low.1,low.2.price⟩

def first : List Token := [.lit 0,.copy 1 4,.copy 1 3]
def second : List Token := [.lit 0,.lit 0,.lit 0,.copy 1 5]

set_option maxHeartbeats 1200000 in
theorem reversal :
    LZ.decode Group.limits [] first = some (List.replicate 8 0) ∧
    LZ.decode Group.limits [] second = LZ.decode Group.limits [] first ∧
    BitPath.score first = 42 ∧ BitPath.score second = 43 ∧
    (BitPath.key 12 first).bits = 140 ∧ (BitPath.key 12 second).bits = 139 := by decide +kernel

end RCompress.Zstd.Joined.Pending
