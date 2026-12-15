import RCompress.Formats.Container.ProfileOrder

open RCompress.Container RCompress.Container.Stream RCompress.Container.Stream.ProfileOrder
open RCompress.Container.Stream.ProfileOrder.Trials RCompress.Container.Stream.Order.Sweep

def main : IO Unit := do
  IO.println "extended,events,strings,valid,active,dead,keys,observations"
  for ext in [false,true] do
    for n in [0:7] do
      let mut total := 0
      let mut ok := 0
      let mut dead := 0
      let mut keys : List Nat := []
      let mut obs : List (List Bool) := []
      for es in strings n do
        unless coverage ext es do throw <| IO.userError "profile"
        let code := es.foldl (next ext) (initial ext)
        let answers := ProfileOrder.observations ext es
        if close ext code then ok := ok+1
        if code.toNat == 0 then dead := dead+1
        if !keys.contains code.toNat then keys := code.toNat::keys
        if !obs.contains answers then obs := answers::obs
        total := total+1
      unless keys.length == obs.length do throw <| IO.userError "separation"
      IO.println s!"{ext},{n},{total},{ok},{total-ok-dead},{dead},{keys.length},{obs.length}"
