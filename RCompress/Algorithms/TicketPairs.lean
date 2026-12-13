import RCompress.Algorithms.BurstTicket

namespace RCompress.Brotli.Encode.Optimal.Burst.Columns
abbrev Price := Option Ticket

/-- Missing prices behave as infinity. On ties keep the left argument. -/
def le : Price → Price → Bool
  | none,some _ => false
  | some a,some b => a.cost ≤ b.cost
  | _,_ => true

def pick (a b : Price) : Price := if le a b then a else b

theorem merge (a b : Price) : Option.merge (minOn Ticket.cost) a b = pick a b := by
  cases a <;> cases b <;> simp [Option.merge,minOn,pick,le]
  split <;> rfl

theorem trans {a b c : Price} (ab : le a b) (bc : le b c) : le a c := by
  cases a <;> cases b <;> cases c <;> simp [le] at * <;> omega

theorem total {a b : Price} (h : ¬le a b) : le b a := by
  cases a <;> cases b <;> simp [le] at * <;> omega

structure Four where
  base : Price
  small : Price
  large : Price
  both : Price
  deriving Repr, BEq

def compareHead (x lo hi e : Price) (within : Bool) : Four :=
  if within then
    if le x hi then
      let s := pick x lo
      ⟨x,s,x,s⟩
    else ⟨pick x e,lo,hi,lo⟩
  else
    if le x e then
      let s := pick x lo
      ⟨x,s,x,s⟩
    else
      let s := pick lo e
      ⟨e,s,e,s⟩

theorem pattern (x lo hi e : Price) (order : le lo hi) :
    compareHead x lo hi e (le hi e) =
      ⟨pick x e,pick x (pick lo e),pick x (pick hi e),pick x (pick lo (pick hi e))⟩ := by
  by_cases top : le hi e
  · by_cases first : le x hi
    · simp [compareHead,pick,top,first,trans first top,trans order top,order]
    · have last : ¬le x lo := fun z => first (trans z order)
      simp [compareHead,pick,top,first,last,trans order top,order]
  · by_cases first : le x e
    · by_cases lower : le lo e
      · simp [compareHead,pick,top,first,lower]
      · simp [compareHead,pick,top,first,lower,trans first (total lower)]
    · by_cases lower : le lo e
      · have last : ¬le x lo := fun z => first (trans z lower)
        simp [compareHead,pick,top,first,lower,last]
      · simp [compareHead,pick,top,first,lower]

theorem switched (x y tail : Price) (order : ¬le x y) :
    pick y (pick x tail) = pick x (pick y tail) := by
  by_cases a : le x tail
  · simp [pick,order,a,total order,trans (total order) a]
  · by_cases b : le y tail <;> simp [pick,a,b,order]

end RCompress.Brotli.Encode.Optimal.Burst.Columns
