import RCompress.Experiments.HazardTrace

namespace RCompress.LZ.Demand.Hazard

def evaluate (slots : Nat) (jobs : List Query) :=
  let h : Bytes := [1,2,3,4]
  let store := Wheel.bank Adler.Pair (slots-1)
  let front := (store.warm Adler.planner Adler.start (Wheel.new _ Adler.start) h).2
  let done := store.exec (noRestore Adler.start) Adler.planner jobs front
  Adler.value (Adler.reset (store.read front 4) (store.read done 10) 6)

theorem source :
    Expands ⟨4,3,3⟩ [1,2,3,4] (twin 4 3) [1,2,3,3,3,3] :=
  decode_iff.mp (by decide +kernel)

theorem eight :
    evaluate 8 examplePlan = Adler.digest [1,2,3,3,3,3] := by decide +kernel

theorem seven :
    evaluate 7 examplePlan = 29163584 ∧
      Adler.digest [1,2,3,3,3,3] = 3407888 := by decide +kernel

end RCompress.LZ.Demand.Hazard
