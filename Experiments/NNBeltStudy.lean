import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.PredecessorInterval

namespace Experiments.NNBeltStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "v,h,p,r,accepted,intervals,minLength,maxLength,reused"
  for v in [7,64,511,4096,32768,131072] do
    for (h,b,r) in [(2,3,4),(2,3,3),(1,2,v+1),(3,4,4),(5,7,6),(8,10,10)] do
      let p := fixed h b r
      let run := match Plan.build p v with
        | .ok t => Except.ok t
        | .error f => Plan.build p (f.atSize-1)
      let .ok s := run | throw <| IO.userError "previous"
      let mut lo := 1
      let mut runs := 0
      let mut small := v
      let mut large := 0
      for _ in [0:v] do
        if lo ≥ s.rows.size then break
        let j := (row s.rows lo).parent
        let c := (row s.rows j).spent
        let hi := min (s.rows.size-1) (Reservation.reach p j c)
        unless lo ≤ hi do throw <| IO.userError "empty"
        for i in [lo:hi+1] do
          unless row s.rows i == (⟨i+c,j⟩ : Plan.Cell) do throw <| IO.userError "affine"
        unless hi+1 ≥ s.rows.size || j < (row s.rows (hi+1)).parent do
          throw <| IO.userError "next"
        runs := runs+1
        small := min small (hi+1-lo)
        large := max large (hi+1-lo)
        lo := hi+1
      unless lo == s.rows.size do throw <| IO.userError "range"
      IO.println s!"{v},{h},{b},{r},{lo-1},{runs},{small},{large},{lo-1-runs}"

end Experiments.NNBeltStudy
