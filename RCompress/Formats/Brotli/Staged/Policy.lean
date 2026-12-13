import RCompress.Formats.Brotli.Staged.Assembly

namespace RCompress.Brotli.Staged
open Wire Script

/-- True requests one atomic read at this site. -/
structure Choices where
  switch : Bool
  modes : Bool
  mapTree : Bool
  run : Bool
  literal : Bool
  command : Bool
  distance : Bool
  deriving BEq,Repr

namespace Choices

def tableWidth (large : Bool) := Limit.allowance (Limit.maximum large)

def Fits (q : Choices) (large : Bool) (w : Nat) :=
  24 ≤ w ∧ (q.switch → 1614 ≤ w) ∧ (q.modes → 512 ≤ w) ∧
  (q.mapTree → 1432 ≤ w) ∧ (q.run → 31 ≤ w) ∧ (q.literal → 1352 ≤ w) ∧
  (q.command → 3592 ≤ w) ∧ (q.distance → tableWidth large ≤ w)

instance (q : Choices) (large : Bool) (w : Nat) : Decidable (Fits q large w) := by
  unfold Fits;infer_instance

def select (large : Bool) (w : Nat) : Choices :=
  ⟨decide (1614 ≤ w),decide (512 ≤ w),decide (1432 ≤ w),decide (31 ≤ w),
    decide (1352 ≤ w),decide (3592 ≤ w),decide (tableWidth large ≤ w)⟩

def mapCost (q : Choices) (n : Nat) :=
  1 + (if q.run then 1 else 2)*n + (if q.mapTree then 1 else 291) + 1

def bill (q : Choices) : Price where
  category := if q.switch then 1 else 325
  modes := if q.modes then 1 else 256
  literalMap := mapCost q 16384
  distanceMap := mapCost q 1024
  literals := if q.literal then 256 else 275*256
  commands := if q.command then 256 else 723*256
  distances := if q.distance then 256 else 1147*256

variable {w : Nat} {large : Bool} {q : Choices}

theorem selected (flag : Bool) (room : 24 ≤ w) : (select flag w).Fits flag w := by
  simp [Fits,select,room]

theorem site {c lo hi : Nat} {b : Bool} (fit : b → c ≤ w) (cost : lo ≤ hi) :
    (if decide (c ≤ w) then lo else hi) ≤ (if b then lo else hi) := by
  cases b <;> simp_all
  split <;> omega

theorem optimal (fit : q.Fits large w) :
    (select large w).bill.total ≤ q.bill.total := by
  obtain ⟨_,a,b,c,d,e,f,g⟩ := fit
  have x := site a (by decide : 1 ≤ 325)
  have y := site b (by decide : 1 ≤ 256)
  have z := site c (by decide : 1 ≤ 291)
  have t := site d (by decide : 1 ≤ 2)
  have l := site e (by decide : 256 ≤ 275*256)
  have i := site f (by decide : 256 ≤ 723*256)
  have r := site g (by decide : 256 ≤ 1147*256)
  simp only [Price.total,bill,mapCost,select,decide_eq_true_eq] at x y z t l i r ⊢;omega

end Choices
end RCompress.Brotli.Staged
