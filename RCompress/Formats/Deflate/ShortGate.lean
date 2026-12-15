import RCompress.Formats.Deflate.ShortFloor
import RCompress.Formats.Deflate.QuietGate
import RCompress.Cost.RequestMonotone

namespace RCompress.Deflate.Variant.Dual
open LZ Wire RCompress.Deflate.Dynamic Describe.Obligation

variable {ts : List Token}

def cut (ts : List Token) (f : Bool) := proposed (Learn.book f ts)
def calls (ts : List Token) (a b : Nat) :=
  if count258 ts = 0 then 1
  else Race.budget (rates ts) a b (header ts false).length (header ts true).length

def screenedShort (ts : List Token) :=
  if count258 ts = 0 then strict ts else produce ts (task ts (cut ts false) (cut ts true))

theorem cut_eq (valid : Ready fixedLL fixedD ts) : screenedShort ts = encode ts := by
  rw [screenedShort]
  split
  next none => exact (quiet valid none).symm
  next =>
    exact run_eq valid (Describe.Obligation.complete (fee ts false))
      (Describe.Obligation.complete (fee ts true))

theorem improve (ts : List Token) :
    calls ts (cut ts false) (cut ts true) ≤ calls ts (threshold ts false) (threshold ts true) := by
  unfold calls
  split
  · exact Nat.le_refl _
  next =>
    apply Race.improves
    · exact Nat.le_max_left ..
    · exact Nat.le_max_left ..
    · exact Describe.Obligation.complete (fee ts false)
    · exact Describe.Obligation.complete (fee ts true)

end RCompress.Deflate.Variant.Dual
