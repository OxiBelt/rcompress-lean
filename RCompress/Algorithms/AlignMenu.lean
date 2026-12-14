import RCompress.Formats.Deflate.AlignCharge

namespace RCompress.Deflate.Splice.Align
open Wire

inductive Action where
  | direct
  | fixed
  | stored
  deriving Repr, DecidableEq, Inhabited

def menu (p : Nat) : List Action :=
  if p%8 = 0 then [.direct]
  else if p%2 = 0 then
    if p%8 = 6 then [.direct,.fixed] else [.direct,.fixed,.stored]
  else [.direct,.stored]

def ticks (p : Nat) := padding p / 2

def pieces (p : Nat) : Action → List Piece
  | .direct => []
  | .fixed => List.replicate (ticks p) ten
  | .stored => [raw]

def cost (p : Nat) := if p%2 = 0 then 10*ticks p else 35+padding (p+3)
def cheapest (p : Nat) : Action :=
  if p%8 = 0 then .direct else if p%2 = 0 then .fixed else .stored

theorem legitimate (r : Dynamic.Rule) (p : Nat) (a : Action) :
    Parts r (pieces p a) [] := by
  cases a with
  | direct => exact .nil
  | fixed => exact repeats r _
  | stored => exact .cons (.stored [] [] (by simp)) .nil

theorem bound (p : Nat) (a : Action) : (pieces p a).length ≤ 3 := by
  cases a <;> simp [pieces,ticks,padding] <;> omega

theorem solution (p : Nat) :
    cheapest p ∈ menu p ∧ endAt p (pieces p (cheapest p)) = p+cost p ∧
      (p+cost p)%8 = 0 ∧ cost p ≤ 41 := by
  by_cases aligned : p%8 = 0
  · simp [cheapest,menu,aligned,pieces,cost,show p%2 = 0 by omega,ticks,padding]
  by_cases even : p%2 = 0
  · rw [cheapest,ite_eq_right aligned,ite_eq_left even,menu,ite_eq_right aligned,
      ite_eq_left even,pieces,fixedPrice,cost,ite_eq_left even]
    unfold ticks padding
    split <;> simp <;> omega
  · simp [cheapest,menu,aligned,even,pieces,rawPrice,cost,padding]
    omega

variable {p q b : Nat}

theorem evenCost (m : Nat) (stop : (p+10*m)%8 = 0) :
    p%2 = 0 ∧ ticks p ≤ m := by
  unfold ticks padding;omega

theorem least (ok : Reach p q b) (aligned : q%8 = 0) : p+cost p ≤ q := by
  obtain ⟨_,short|long⟩ := ok
  · obtain ⟨m,_,le,same⟩ := short
    obtain ⟨even,steps⟩ := evenCost m (same.trans aligned)
    rw [cost,ite_eq_left even];omega
  · unfold cost ticks padding;split <;> omega

theorem exact {r : Dynamic.Rule} {xs : List Piece} (valid : Parts r xs [])
    (stop : (endAt p xs)%8 = 0) :
    (encode p (pieces p (cheapest p))).length ≤ (encode p xs).length := by
  have le := least (allowed valid rfl p) stop
  have eq := (solution p).2.1
  unfold endAt at le eq
  omega

end RCompress.Deflate.Splice.Align
