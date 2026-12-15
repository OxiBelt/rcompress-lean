import RCompress.Formats.Container.TileMenu

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart
namespace TMenuStudy

def cases : List (String × Word) :=
  [("all-pad",List.replicate 521 none),
   ("all-visible",List.replicate 129 (some false)),
   ("striped",(List.replicate 67 [some false,none,none,some true]).flatten),
   ("rare",(List.replicate 33 (List.replicate 13 none++[some true])).flatten),
   ("variable",(List.range 311).map (fun i => if (i*17+i/11)%19 < 5 then some (i%2 == 0) else none)),
   ("near-cap",List.replicate 102 none++[some true]++List.replicate 98 none++[some false])]

def trial (name : String) (ts : Word) : IO Unit := do
  let w := 18
  let classes := Menu.survey w ts
  let all := classes.flatten
  let pool := classes.flatMap Menu.frontier
  let points := Menu.frontier pool
  unless all.length == 12800 && !points.isEmpty do throw <| IO.userError "menu"
  for row in all do
    unless points.any (fun p => p == row || decide (Menu.dominates p row)) do
      throw <| IO.userError "missing point"
  for row in points do
    let cfg := row.config
    let post : Wire.Bits := [true,false,false,false,true]
    let some bs := Tiles.Blocks.Restart.Envelope.encode w cfg ts |
      throw <| IO.userError "count"
    unless bs.length == row.bits &&
        Tiles.Blocks.Restart.Envelope.decode w (bs++post) == some (ts,post) &&
        !all.any (fun other => decide (Menu.dominates other row)) do
      throw <| IO.userError "domination"
    let dir := Tiles.Blocks.Restart.width cfg.depth * row.runs
    IO.println s!"{name},{span ts},{all.length},{pool.length},{cfg.cap},{cfg.depth},{row.bits},{(row.bits+7)/8},{row.groups},{row.runs},{row.longest},{dir}"
  (← IO.getStdout).flush

end TMenuStudy

def main : IO Unit := do
  IO.println "workload,extent,profiles,local,cap,depth,bits,bytes,groups,runs,observed_depth,tag_bits"
  for (name,ts) in TMenuStudy.cases do TMenuStudy.trial name ts
