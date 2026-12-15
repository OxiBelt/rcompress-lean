import RCompress.Formats.Container.VarintCircuit

open RCompress RCompress.Wire Varint.Stream Varint.Stream.Network
open Varint.Stream.Network.Enumeration

def main : IO Unit := do
  IO.println "lanes,ordered_shapes,min_depth,optimal_shapes,joins,probes,mask_tests"
  for n in [0:10] do
    let shapes := all n n
    let some (h,_) := shapes.minOn? Prod.fst | throw <| IO.userError "enumeration"
    let opt := (shapes.filter (fun p => p.1 == h)).length
    let c := plan (height n) 0 n
    unless h == c.depth && c.joins == n-1 && c.probes == List.range n &&
        shapes.all (fun p => p.2 == c.joins) do throw <| IO.userError "depth or probes"
    for v in [0:2^n] do
      let xs := patterned v
      let t := c.run xs
      unless t == Tile.fold (segment xs 0 n) && t.closed == flag n xs do
        throw <| IO.userError "pattern"
    IO.println s!"{n},{shapes.length},{h},{opt},{c.joins},{c.probes.length},{2^n}"
