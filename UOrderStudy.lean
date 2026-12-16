import RCompress.Formats.Zstd.Reverse.DeferredOrder

open RCompress Zstd Backward Backward.Deferred

def entries (ds : List Nat) :=
  let ps := Prior.zero :: (ds.map Prior.one ++ ds.flatMap fun a =>
    (ds.erase a).map (Prior.two a))
  ps.flatMap fun p => ds.filterMap fun d =>
    let x : Deferred.Entry := ⟨p,d,false,false⟩
    if x.Valid then some x else none

def earlier (xs : List Nat) (a b : Deferred.Entry) :=
  decide (b.prior.has a.target) &&
    xs.all fun d => decide (a.prior.has d → b.prior.has d)

def main : IO Unit := do
  IO.println "alphabet,entries,ordered_pairs,visits,both_pending"
  for n in [1:8] do
    let ds := List.range' 1 n
    let xs := entries ds
    let mut pairs := 0
    let mut remain := 0
    for a in xs do
      for b in xs do
        if !earlier ds a b then continue
        unless a.prior.level < b.prior.level && a.target != b.target do
          throw <| IO.userError "strict"
        pairs := pairs+1
        for d in ds do
          if let some x := (a.update d).pending then
            if let some y := (b.update d).pending then
              unless earlier ds x y && earlier ds (Deferred.Entry.start d false) x do
                throw <| IO.userError "order"
              remain := remain+1
    IO.println s!"{n},{xs.length},{pairs},{pairs*n},{remain}"
