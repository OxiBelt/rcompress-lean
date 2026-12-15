import RCompress.Formats.Container.TileBlockTrade

open RCompress RCompress.Container Tiles

namespace TTradeStudy

structure Row where
  cap : Nat
  compact : Bool
  slots : Nat
  bits : Nat
  peak : Nat
  depth : Nat

def dominates (a b : Row) : Bool :=
  let x := [a.bits,a.slots,a.peak,a.depth]
  let y := [b.bits,b.slots,b.peak,b.depth]
  x != y && (x.zip y).all (fun (i,j) => i ≤ j)

def trial (name : String) (ts : Word) : IO Unit := do
  let mut rows := #[]
  let tail : Wire.Bits := [false,true,false,true]
  for cap in [4:104] do
    let groups := Blocks.pack cap ts
    let fixed := Blocks.emit Blocks.fixed cap groups
    let rev := Blocks.encode cap ts
    let high := (groups.map span).foldl max 0
    let n := groups.length
    unless rev.length ≤ fixed.length && Blocks.load (Blocks.previous cap) cap n (rev++tail) ==
        some (ts,tail) && Blocks.load Blocks.fixed cap n (fixed++tail) == some (ts,tail) do
      throw <| IO.userError "rank"
    rows := rows.push (Row.mk cap false n fixed.length high 1)
    rows := rows.push (Row.mk cap true n rev.length high n)
  for r in rows do
    let keep := !(rows.any (dominates · r))
    IO.println s!"{name},{span ts},{r.cap},{r.compact},{r.slots},{r.bits},{r.peak},{r.depth},{keep}"

def cases : List (String × Word) :=
  [("all-pad",List.replicate 521 none),
   ("all-visible",List.replicate 129 (some false)),
   ("striped",(List.replicate 67 [some false,none,none,some true]).flatten),
   ("rare",(List.replicate 33 (List.replicate 13 none++[some true])).flatten),
   ("variable",(List.range 311).map (fun i => if (i*17+i/11)%19 < 5 then some (i%2 == 0) else none)),
   ("near-cap",List.replicate 102 none++[some true]++List.replicate 98 none++[some false])]

end TTradeStudy

def main : IO Unit := do
  IO.println "workload,extent,cap,reverse,blocks,bits,peak_extent,rank_depth,pareto"
  for (name,ts) in TTradeStudy.cases do TTradeStudy.trial name ts
