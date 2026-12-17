import RCompress.Algorithms.Checkpoint.Variable.CanonicalBase
import RCompress.Algorithms.Checkpoint.CheckpointMinimum

namespace RCompress.LZ.Checkpoint.Variable
open Credit

variable {p : Limits} {ts : List Token} {h g : Bytes} {r : Nat}

theorem fixedEq (valid : Supported p ts)
    (a : (Credit.bill ts).seed = h.length) (b : (Credit.bill ts).seed = g.length) (r : Nat) :
    observe p r h ts = observe p r g ts ↔
      code (Credit.bill ts).seed r ts h = code (Credit.bill ts).seed r ts g := by
  obtain ⟨x,ok⟩ := canRun valid (Nat.le_of_eq a)
  have len := b.symm.trans a
  rw [a]
  constructor
  · exact Checkpoint.refine ok len r
  · intro same
    have l := (achieved ok r h rfl).2
    have u := (achieved ok r g len).2
    rw [same] at l
    exact l.symm.trans u

theorem sparseEq (valid : Supported p ts)
    (a : (Credit.bill ts).seed ≤ h.length) (b : (Credit.bill ts).seed ≤ g.length)
    (cut : residual r ts ≤ (Credit.bill ts).seed) :
    observe p r h ts = observe p r g ts ↔
      code (Credit.bill ts).seed r ts (canonical r ts h) =
      code (Credit.bill ts).seed r ts (canonical r ts g) := by
  rw [(normalize valid a r).1,(normalize valid b r).1]
  exact fixedEq valid (narrow cut a).symm (narrow cut b).symm r

theorem denseEq (valid : Supported p ts)
    (a : (Credit.bill ts).seed ≤ h.length) (b : (Credit.bill ts).seed ≤ g.length)
    (cut : (Credit.bill ts).seed ≤ residual r ts) :
    observe p r h ts = observe p r g ts ↔ canonical r ts h = canonical r ts g := by
  obtain ⟨x,ok⟩ := canRun valid a
  constructor
  · intro eq
    rw [wide cut,wide cut]
    exact ((outcome ok r g).mp eq).2
  · intro eq
    rw [(normalize valid a r).1,(normalize valid b r).1,eq]

end RCompress.LZ.Checkpoint.Variable
