import RCompress.Algorithms.Reservation.GrowingShared
import RCompress.Experiments.Shared

namespace Experiments.OASharedStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "case,id,bytes,output,cuts,exact,short,badDictionary"
  let some std := standard | throw <| IO.userError "standard"
  let raw := (List.range 129).map Nat.toUInt8
  let custom := {Experiments.SharedVectors.custom with lz := raw}
  let dict := custom.put
  let words := [(1,"(ijkl)"),(2,"(mnop)"),(3,"jjkl"),(5,"hijk"),(9,"abcd"),(11,"time")]
  let transformed := words.map fun (i,label) =>
    let out := label.toUTF8.toList
    ("word",i,Shared.One.emit out.length (129+i) 4,out)
  let crossing := [1,2,3,4,7,129].map fun j =>
    let out := [65,66,67] ++ ((raw.drop (129-j) ++ [65,66,67]).take 4)
    ("cross",j,Experiments.SharedVectors.cross (3+j),out)
  for (name,id,wire,want) in transformed++crossing do
    let mut ok := 0
    let mut low := 0
    let mut missing := 0
    for cut in [0:wire.length+1] do
      let parts := [wire.take cut,[],wire.drop cut]
      for pol in [Strategy.terminal,.minimax,.powers] do
        let run := fun k d => Growth.shared ⟨pol,k⟩ std false d parts
        unless run want.length dict == some want do throw <| IO.userError s!"decode {name} {id}"
        ok := ok+1
        unless (run (want.length-1) dict).isNone do throw <| IO.userError "short"
        low := low+1
        unless (run want.length dict.dropLast).isNone do throw <| IO.userError "dictionary"
        missing := missing+1
    IO.println s!"{name},{id},{wire.length},{want.length},{wire.length+1},{ok},{low},{missing}"

end Experiments.OASharedStudy
