import RCompress.Experiments.PeakSchedule

namespace RCompress.Brotli.Limit.Peak
open Wire

variable {n i k : Nat}

theorem constant {α : Type} (x : α) (small : i < 256) :
    (List.replicate 256 x).toArray[i]? = some x := by
  rw [List.getElem?_toArray,List.getElem?_replicate_of_lt small]

theorem lookup (code : Code) (low : 256 ≤ n) (small : i < n) :
    (do
      let selected ← (positions n).toArray[i]?
      (List.replicate 256 code).toArray[selected]?) = some code := by
  obtain ⟨length,range⟩ := inventory low
  have room : i < (positions n).length := by omega
  have ok := (range _).mp (List.getElem_mem room)
  rw [List.getElem?_toArray,List.getElem?_eq_getElem room,Option.bind_eq_bind,Option.bind_some]
  exact constant _ ok

theorem literalLookup (flag : Design) (small : i < 256) (low : k < 64) :
    (tables flag).literal i k = some litCode :=
  lookup litCode (by decide : 256 ≤ 16384) (by omega : 64*i+k < 16384)

theorem distanceLookup (flag : Design) (small : i < 256) :
    (tables flag).distance i 2 = some (distanceCode flag) :=
  lookup (distanceCode flag) (by decide : 256 ≤ 1024) (by omega : 4*i+0 < 1024)

theorem commandLookup (flag : Design) (small : i < 256) :
    (tables flag).commands[i]? = some cmdCode := constant _ small

theorem mode (flag : Design) (small : i < 256) : (tables flag).modes[i]? = some 0 :=
  constant _ small

def req : Command := ⟨1,2,false⟩

theorem readLengths (r : Bits) : (commandLengths 136).run r = some (req,r) := by
  have h := (command_roundtrip (c := req) (by unfold Command.Valid req;decide) r).2
  rw [show tagOf req = 136 by decide +kernel,show tailOf req = [] by decide +kernel,List.nil_append] at h
  exact h

theorem readDistance (flag : Design) (recent : Recent) (r : Bits) :
    ((tables flag).params.distance recent 16).run r = some (1,r) := by
  cases flag with | mk large size lo hi => cases large <;> rfl

end RCompress.Brotli.Limit.Peak
