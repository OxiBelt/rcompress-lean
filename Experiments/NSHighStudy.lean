import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RegretUpper

namespace Experiments.NSHighStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "v,upper,forcedPrice,forcedRegret,belowAccepted,unitPrice,unitRegret"
  for v in [1,2,3,4,7,8,31,32,127,255,256,1024,4096,32768,131072] do
    let p : Budget := {
      cap := fun _ => ⟨v,v,v⟩
      monotone := by intros;exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    }
    match out : Plan.build p v with
    | .error _ => throw <| IO.userError "availability"
    | .ok s =>
      let c := profile out
      let bill := (Plan.row s.rows v).spent
      let loss := bill-c.amount 1
      let below := decide (1 < v) && possible p c v (v-2)
      unless loss == v-1 && !below && possible p c v (v-1) do
        throw <| IO.userError "sharp"
      let unit := fixed 1 2 (v+1)
      match h : Plan.build unit v with
      | .error _ => throw <| IO.userError "unit"
      | .ok u =>
        unless possible unit (profile h) v 0 do throw <| IO.userError "regret"
        IO.println s!"{v},{v-1},{bill},{loss},{below},{(Plan.row u.rows v).spent},0"

end Experiments.NSHighStudy
