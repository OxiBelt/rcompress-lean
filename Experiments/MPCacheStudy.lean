import RCompress.Formats.Brotli.Snapshots.Order.WeightedAccess

namespace Experiments.MPCacheStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,pages,cap,hint,bytes,objectives,queries,orderChecksum"
  for n in [0,1,3,5,7,9] do
    for b in [0,1,7,32,255,256] do
      let ps := (List.range b).map fun i => OrderDP.members n ((29*i+377)%2^n)
      let f := Family.mk ps (OrderDP.members n (7%2^n))
      for cap in [0,2^n,2*2^n] do
        for hint in [1,3] do
          let cache := f.prepare Zeta.units hint cap n
          let mut check := 0
          for goal in [Aim.sum,Aim.body,Aim.two] do
            let oracle := f.target n goal
            let fees := cache.fee goal
            for m in [:2^n] do
              unless fees m == oracle m do throw <| IO.userError "model mismatch"
            let order := cache.assign goal
            let ref := OrderDP.packed.optimize n oracle
            unless order == ref.rev.reverse do throw <| IO.userError "tie changed"
            check := order.foldl (fun c x => (c*31+x+1)%65521) check
          unless cache.prior.extra ≤ cap do throw <| IO.userError "grant"
          IO.println s!"{n},{f.pages},{cap},{hint},{cache.prior.extra},{3},{3*2^n},{check}"

end Experiments.MPCacheStudy
