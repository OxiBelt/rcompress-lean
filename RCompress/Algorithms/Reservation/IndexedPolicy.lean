import RCompress.Algorithms.Reservation.ProfileLookup
import RCompress.Algorithms.Reservation.PowerSchedule

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

/-- Stream the prefix chosen for j, then the terminal reservation.
    The parent can be retained across queries. -/
def event (v j i : Nat) : Option Nat :=
  if v = 0 then none
  else if i < Inverse.Binary.depth j then Inverse.Binary.event j i
  else if i = Inverse.Binary.depth j then some v else none

theorem eventEq (v j i : Nat) :
    event v j i = (restore v j).reverse[i]? := by
  rw [event,restore]
  split
  next => simp
  next =>
    rw [List.reverse_cons,List.getElem?_append,List.length_reverse,Inverse.Binary.length,
      List.getElem?_singleton,Inverse.Binary.eventEq]
    have eq : (Inverse.Binary.schedule j).reverse = Inverse.forward 2 3 1 j := by
      rw [Inverse.Binary.schedule,Inverse.path,List.reverse_reverse]
    rw [eq]
    split
    · rfl
    next late =>
      have iff : i-Inverse.Binary.depth j = 0 ↔ i = Inverse.Binary.depth j := by omega
      simp only [iff]

def request (v g i : Nat) := (lookup v g).map (fun j => event v j i)

theorem requestEq (v g i : Nat) :
    request v g i = (solveLimit twice v g).map (fun xs => xs.reverse[i]?) := by
  rw [request,← lookupEq,Option.map_map]
  simp only [Function.comp_def,eventEq]

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
