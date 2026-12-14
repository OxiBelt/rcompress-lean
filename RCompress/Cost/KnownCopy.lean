import RCompress.Algorithms.GuardTable

namespace RCompress.Deflate.Screen.Residual.Known
open LZ

/-- The starting position is part of the problem, fixed before
    any tokens arrive. The summary need only answer at that p. -/
def Same (p : Nat) (s t : Meter) :=
  ∀ ts : List Token, reply (consume s ts) p = reply (consume t ts) p

def twin (s : Meter) := s.add (.copy 1 3)
def strong (s : Meter) := Variable (twin s)
instance (s : Meter) : Decidable (strong s) := by unfold strong;infer_instance

variable {s t : Meter} {p : Nat}

theorem Same.symm (h : Same p s t) : Same p t s := fun ts => (h ts).symm

theorem rotate (ok : Form s) (p q : Nat) (ts : List Token) :
    reply (consume s (.copy (offset ((q+8-p%8)%8)) 3::ts)) p =
    reply (consume (twin s) ts) q := by
  let e := (q+8-p%8)%8
  have price := (representative (e := e) (by unfold e;omega)).2.2
  have one : fixedPrice (.copy 1 3) = 12 := by decide +kernel
  change reply (consume (s.add (.copy (offset e) 3)) ts) p = _
  rw [joined (move ok _).small,twin,joined (move ok _).small]
  simp only [reply,check,Meter.add,cost_eq,price,one,fee,Bool.false_eq_true,false_and,↓reduceIte]
  rw [show (((s.phase+(12+e))%8+delta ts)%8+p)%8 =
      (((s.phase+12)%8+delta ts)%8+q)%8 by unfold e;omega]

theorem transfer (a : Form s) (b : Form t) (matchAt : Same p s t) :
    Matches (twin s) (twin t) := by
  intro ts q
  rw [← rotate a p,← rotate b p]
  exact matchAt _

theorem criteria (s : Meter) :
    strong s ↔ s.sum ≤ 77 ∧ s.sum ≤ 7*s.n+14 := by
  simp [strong,twin,Variable,Meter.add,fee];omega

theorem reserve (h : strong s) : Bonus (twin s) ↔ Bonus s := by
  rw [criteria] at h
  simp only [Bonus,twin,Meter.add,fee,Bool.false_eq_true,false_and,↓reduceIte];omega

theorem expose (a : Form s) (b : Form t) (matchAt : Same p s t) (on : strong s) :
    strong t ∧ key s = key t := by
  have same := transfer a b matchAt
  have x : Form (twin s) := move a _
  have y : Form (twin t) := move b _
  obtain ⟨active,charge,phase⟩ := equalBill x y on same
  have full := (exact x y).mp same
  have hs := criteria s |>.mp on
  have other : strong t := active
  have ht := criteria t |>.mp other
  have vv : Variable s := by unfold Variable;omega
  have ww : Variable t := by unfold Variable;omega
  have small := a.small
  have short := b.small
  simp only [twin,Meter.add,fee,Bool.false_eq_true,false_and,↓reduceIte] at charge phase
  have n : s.sum = t.sum := by omega
  have r : s.phase = t.phase := by omega
  have vs : Variable (twin s) := on
  refine ⟨other,?_⟩
  simp only [key,vv,ww,vs,active,reserve on,reserve other,↓reduceIte] at full ⊢
  rw [n,r]
  by_cases l : Bonus s <;> by_cases v : Bonus t <;>
    simp [l,v,twin,Meter.add] at full ⊢
  exact full.1

end RCompress.Deflate.Screen.Residual.Known
