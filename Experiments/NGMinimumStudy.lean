import RCompress.Algorithms.Checkpoint.Variable.ExactCapacity

namespace Experiments.NGMinimumStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,credit,reach,queries,multiStateTraces,oneLessCollision"
  for w in [0,1,2,4,8] do
    let p := Limits.mk w 3 7
    for k in [0,1,2,3,4,6,7,8,16] do
      for r in [0,1,2,3,4,8,32] do
        let stamp := fun (z : Except Fault (Bytes × State)) => (response z,z.toOption)
        let mut queries := 0
        let mut tight := 0
        let mut failure := 0
        for d in [0,1,2,3,4,8,16] do
          let ts := [Token.copy d 3,Token.lit 9,Token.copy 2 3]
          let cap := total p r k ts
          for n in [0,1,2,4,8,16] do
            let h := (List.range n).map (fun i => (31*i+n).toUInt8)
            let v := rank p r k ts h
            let g := exampleSource p r k ts v
            let i := stamp (Checkpoint.stream p r h k ts)
            unless v < cap && stamp (Checkpoint.stream p r g k ts) == i do
              throw <| IO.userError "complete representation"
            queries := queries+1
          if 1 < cap then
            let a := exampleSource p r k ts 0
            let b := exampleSource p r k ts (cap-1)
            tight := tight+1
            if stamp (Checkpoint.stream p r a k ts) != stamp (Checkpoint.stream p r b k ts) &&
                rank p r k ts a % (cap-1) == rank p r k ts b % (cap-1) then
              failure := failure+1
        unless tight == failure do throw <| IO.userError "alias"
        IO.println s!"{w},{k},{r},{queries},{tight},{failure}"

end Experiments.NGMinimumStudy
