import RCompress.Formats.Zstd.Reverse.DeferredRelease

open RCompress Zstd Backward Backward.Deferred

def records (ds : List Nat) :=
  Prior.zero :: (ds.map Prior.one ++ ds.flatMap fun a =>
    (ds.erase a).map (Prior.two a))

def main : IO Unit := do
  IO.println "alphabet,entries,events,target,third,waiting"
  for n in [1:13] do
    let ds := List.range' 1 n
    let mut entries := 0
    let mut same := 0
    let mut third := 0
    let mut waiting := 0
    for p in records ds do
      for v in ds do
        let x : Deferred.Entry := ⟨p,v,false,false⟩
        if !(decide x.Valid) then continue
        entries := entries+1
        for d in ds do
          let out := x.update d
          let prior := (ds.filter (fun z => decide (p.has z)))
          if let some y := out.pending then
            unless decide y.Valid && d != v &&
                ds.all (fun z => decide (y.prior.has z) == (d::prior).contains z) do
              throw <| IO.userError "survivor"
            waiting := waiting+1
          else if d == v then same := same+1
          else
            unless (d::prior).eraseDups.length == 3 do throw <| IO.userError "release"
            third := third+1
    IO.println s!"{n},{entries},{entries*n},{same},{third},{waiting}"
