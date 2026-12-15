import RCompress.Formats.Container.StreamOrder

open RCompress.Container RCompress.Container.Stream.Order
open RCompress.Container.Stream.Order.Sweep

def main : IO Unit := do
  IO.println "events,strings,valid,live_incomplete,dead,control_states,observations"
  for n in [0:7] do
    let mut total := 0
    let mut ok := 0
    let mut dead := 0
    let mut ranks : List Nat := []
    let mut rows : List (List Bool) := []
    for es in strings n do
      let ref := scan false .other 0 es
      let q := state es
      let v := answers es
      unless ref == walk (some .ready) 0 es && ref.isSome == accept q do
        throw <| IO.userError "order or resource count"
      if ref.isSome then ok := ok+1
      if q.isNone then dead := dead+1
      if !ranks.contains (rank q) then ranks := rank q::ranks
      if !rows.contains v then rows := v::rows
      total := total+1
    unless ranks.length == rows.length do throw <| IO.userError "observation"
    IO.println s!"{n},{total},{ok},{total-ok-dead},{dead},{ranks.length},{rows.length}"
