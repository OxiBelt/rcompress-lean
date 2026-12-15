import RCompress.Formats.Container.TileRestartOpt

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart

namespace TFeeStudy

def all : List Word → List Plan
  | [] => [[]]
  | g::gs => (all gs).flatMap fun rs =>
    match rs with
    | [] => [[[g]]]
    | h::t => [[g]::rs,(g::h)::t]

def periodic (c d : Nat) (gs : List Word) :=
  payload c gs + ((gs.zipIdx.filter fun item => item.2%d == 0).map
    fun item => opening c d item.1).sum

def mainCase (c d n : Nat) : IO Unit := do
  let mut tried := 0
  let mut worse := 0
  let mut peak := 0
  for mask in [:2^n] do
    let gs := (List.range n).map fun i => if mask.testBit i then marked c else blank c
    let nominal := periodic c d gs
    let mut best := nominal+1
    let mut attained := false
    for rs in all gs do
      unless rs.all (·.length ≤ d) do continue
      let size := (wire c d rs).length
      unless size == payload c gs + fees c d rs && rs.flatten == gs do
        throw <| IO.userError "price"
      attained := attained || size == nominal
      best := min best size
      tried := tried+1
    unless attained do throw <| IO.userError "missing regular plan"
    if best < nominal then worse := worse+1
    peak := max peak (nominal-best)
  IO.println s!"{c},{d},{n},{2^n},{tried},{worse},{peak}"

end TFeeStudy

def main : IO Unit := do
  IO.println "cap,depth,blocks,layouts,legal_partitions,regular_loses,largest_delta"
  for cap in [4,6,8] do
    for depth in [1,2,3,4] do
      for n in [1:8] do TFeeStudy.mainCase cap depth n
