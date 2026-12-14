import RCompress.Algorithms.CheapTest

namespace RCompress.Deflate.Screen
open LZ

/-- Only the fixed-code phase is needed for the byte test.
    Accumulate at the final rounding offset, including the
    control bits, the terminator and the seven rounding bits. -/
structure Meter where
  n : Nat
  sum : Nat
  phase : Nat
  deriving DecidableEq, BEq, Repr

def measure (pos : Nat) (ts : List Token) : Meter :=
  ⟨ts.length,total false ts,(pos+fixedBits ts+7)%8⟩

def Meter.yes (s : Meter) := check s.n s.sum s.phase

def cost : Token → Nat
  | .lit b => symbolWidth b.toNat
  | .copy d n =>
    if 1 ≤ d ∧ d ≤ 32768 ∧ 3 ≤ n ∧ n ≤ 258 then
      let l := Arithmetic.length n
      symbolWidth (257+l.symbol) + l.width + 5 + (Arithmetic.distance d).width
    else fixedPrice (.copy d n)

theorem cost_eq : cost = fixedPrice := by
  funext t
  cases t with
  | lit => rfl
  | copy d n =>
    rw [cost]
    split
    next h =>
      rw [Arithmetic.length_eq h.2.2.1 h.2.2.2,Arithmetic.distance_eq h.1 h.2.1];rfl
    next => rfl

def Meter.add (s : Meter) (t : Token) : Meter :=
  ⟨s.n+1,s.sum+fee false t,(s.phase+cost t)%8⟩

theorem append (pos : Nat) (ts : List Token) (t : Token) :
    (measure pos ts).add t = measure pos (ts++[t]) := by
  simp only [Meter.add,measure,total,cost_eq,Shortest.total,Bellman.sum,List.map_append,
    List.map_singleton,List.sum_append,List.sum_singleton,List.length_append,List.length_singleton,
    Meter.mk.injEq,true_and];omega

theorem answer (pos : Nat) (ts : List Token) : (measure pos ts).yes = test pos ts := by
  rw [simplified,Meter.yes,measure]
  simp only [check,Nat.mod_mod]

def scan : Nat → Meter → List Token → Bool
  | _,s,[] => s.yes
  | 0,_,_::_ => false
  | k+1,s,t::ts => scan k (s.add t) ts

theorem scanned (pos : Nat) (k : Nat) (pre tail : List Token) :
    scan k (measure pos pre) tail =
      ((tail.drop k).isEmpty && test pos (pre++tail)) := by
  induction tail generalizing k pre with
  | nil => cases k <;> simp [scan,answer]
  | cons t ts ih =>
    cases k with
    | zero => rfl
    | succ k => rw [scan,append,ih,List.append_assoc];rfl

def quick (pos : Nat) (ts : List Token) := scan 12 ⟨0,0,(pos+1)%8⟩ ts

theorem quick_eq (pos : Nat) (ts : List Token) : quick pos ts = probe pos ts := by
  have empty : measure pos [] = ⟨0,0,(pos+1)%8⟩ := by
    simp [measure,Shortest.total,Bellman.sum,total];omega
  rw [quick,← empty,scanned];rfl

def writer (xs : Bytes) (ts : List Token) :=
  if quick 0 ts then Training.fallback xs ts else Training.pick xs ts

theorem selected {h xs : Bytes} {ts : List Token} (ok : Expands limits h ts xs) :
    writer xs ts = Training.pick xs ts := by
  rw [writer,quick_eq]
  exact identical ok

end RCompress.Deflate.Screen
