import RCompress.Algorithms.Checkpoint.Variable.PacketStability

namespace Experiments.NGStableStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,grant,packets,changedSource,changedLength,largestWitness"
  for w in [0,1,2,4,16,32,128] do
    let p := Limits.mk w 1 258
    for k in [0,1,3,4,7,8,32] do
      let mut cases := 0
      let mut changed := 0
      let mut length := 0
      let mut peak := 0
      for n in [0,1,2,4,8,w,w+1,2*w+1] do
        let h := (List.range n).map (fun i => (19*i+7).toUInt8)
        for d in [0,1,4,16,w/2,w,w+1] do
          let ts := if d == 0 then [Token.lit 97] else [Token.copy d 3,Token.copy 1 4]
          for r in [0,1,4,8,w/2,w,w+1] do
            let z := save p r k ts h
            let g := candidate p r k ts z
            unless save p r k ts g == z && g.length ≤ w do throw <| IO.userError "representative"
            cases := cases+1
            if h != g then changed := changed+1
            if n != g.length then length := length+1
            peak := max peak g.length
      IO.println s!"{w},{k},{cases},{changed},{length},{peak}"

end Experiments.NGStableStudy
