import RCompress.Formats.Zstd.Joint.BitTariff

open RCompress LZ LZ.Wave Zstd Zstd.Joined

namespace ZBitStudy

def test (n : Nat) (v : Bytes) : IO Unit := do
  let ts := LZ.enumerate Group.limits [] v
  let mut raw := 0
  let mut pending := 0
  let mut bits := 0
  let mut final := 0
  let mut states := []
  for path in ts do
    let q := Joined.machine.record path
    let b := BitPath.score path
    unless Joined.machine.cost path == b &&
        Joint.Oracle.spellings Joined.machine.tariff path == [b] &&
        q.tags.length == path.length && LZ.decode Group.limits [] path == some v do
      throw <| IO.userError "tariff"
    if !states.contains q.state then states := q.state :: states
    if q.state.done then raw := raw+1 else pending := pending+1
    bits := bits+q.bits
    final := final+Joined.endCharge q.state
  IO.println s!"{n},{v.length},{ts.length},{raw},{pending},{states.length},{bits},{final}"

end ZBitStudy

def main : IO Unit := do
  IO.println "case,length,parses,no_match,has_match,states,committed,closing"
  let data : List Bytes := [[],[1],[1,1,1],[1,1,1,1],[0,1,0,1,0,1],[2,1,2,1,1,2,1,1,2,1],
    List.replicate 10 0,List.replicate 11 4,(List.range 14).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in data.zipIdx do ZBitStudy.test id v
