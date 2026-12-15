import RCompress.Cost.BidCount

namespace RCompress.PrefixCode.Bid

def shifted (b p f : Nat) :=
  let j := shift p f
  let d := if atLevel f j ≤ p then j else j-1
  max 1 (min b d)

variable {b p f : Nat} {xs : List Nat}

theorem shifted_eq (pos : 0 < f) (b p : Nat) : shifted b p f = choose b p f := by
  have limits := range pos p
  simp only [shifted,choose]
  by_cases zero : shift p f = 0
  · split <;> omega
  · have eq := needed (p := p) pos (show 0 < shift p f by omega)
    split <;> omega

def fastNeed (b p : Nat) (xs : List Nat) :=
  (xs.map (fun f => Dual.slots b (shifted b p f))).sum

def quick (b : Nat) (xs : List Nat) :=
  search (fun p => decide (fastNeed b p xs ≤ 2^b)) 0 (atLevel (peak xs) b)

theorem fast_eq (pos : Positive xs) (b p : Nat) : fastNeed b p xs = need b p xs := by
  apply congrArg List.sum
  exact List.map_congr_left (fun f mem => congrArg (Dual.slots b) (shifted_eq (pos f mem) _ _))

theorem quick_eq (pos : Positive xs) (b : Nat) : quick b xs = find b xs := by
  simp only [quick,find,fast_eq pos];rfl

end RCompress.PrefixCode.Bid
