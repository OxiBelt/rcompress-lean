import RCompress.Formats.Gzip.CClueModel

open RCompress Gzip Gzip.Resume.Language
namespace CClueStudy

def test (s : Stamp) (m : Nat) : IO Unit := do
  let rows := stages s m
  let mut seen : Std.HashSet Nat := {}
  let mut probes := 0
  let mut peak := 0
  for q in rows do
    let witness := q.probe
    let tail : Bytes := [17,91,43]
    unless witness.length == q.minimum && reader.fromState (endOf q) (witness++tail) == some ((),tail)
        && (witness.isEmpty || (reader.fromState (endOf q) witness.dropLast).isNone) do
      throw <| IO.userError "completion"
    if !decide q.boundary then
      unless classify q.signature == q.kind do throw <| IO.userError "shape"
      for b in [0,1,2] do
        let xs := (q.next b).probe
        unless reader.fromState (endOf q) (b::xs) == some ((),[]) do
          throw <| IO.userError "derivative"
        probes := probes+1
    seen := seen.insert q.minimum
    peak := max peak q.minimum
  IO.println s!"{s.isSome},{m},{rows.length},{seen.size},{probes},{peak}"

end CClueStudy

def main : IO Unit := do
  IO.println "crc,strings,states,distinct_minima,probes,maximum"
  for c in [none,some 0x8150d036#32] do
    for n in [:3] do CClueStudy.test c n
