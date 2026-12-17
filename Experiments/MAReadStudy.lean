import RCompress.Formats.Shared.Search.Trade.PlanWitness

namespace Experiments.MAReadStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let t : Tariffs := fun _ => ⟨⟨16,0,1088⟩, fun j p =>
    let k := j.rows.length
    match p with
    | .scan => ⟨0,k*16,0⟩
    | .post => ⟨4*k,16,25*slots k⟩
    | .project => ⟨0,k,0⟩⟩
  IO.println "classes,frontier,readbacks,totalAssignments,projected,posted,scanned"
  for n in [:17] do
    let js := (List.range n).map fun i =>
      Job.mk ⟨[UInt8.ofNat i],.moving (i%2 == 0),[]⟩ (consecutive (1+i%7))
    let ps := Trade.frontier t js
    let mut counts := [0,0,0]
    let mut readbacks := 0
    for p in ps do
      let sel := restore p
      unless measure t js sel == p.bill &&
          p.route.all (fun (j,a) => sel j == a) do throw <| IO.userError "readback"
      for j in js do
        let k := match sel j with
          | .project => 0
          | .post => 1
          | .scan => 2
        counts := counts.modify k (·+1)
      readbacks := readbacks+1
    unless counts.sum == n*ps.length do throw <| IO.userError "coverage"
    IO.println s!"{n},{ps.length},{readbacks},{counts.sum},{counts[0]!},{counts[1]!},{counts[2]!}"

end Experiments.MAReadStudy
