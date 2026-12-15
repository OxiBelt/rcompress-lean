import RCompress.Algorithms.Waves.AncestorShortcuts

open RCompress RCompress.LZ.Wave

namespace WShortStudy

def traces : Nat → List (List Op)
  | 0 => [[]]
  | n+1 =>
    let before := traces n
    let options := Op.byte 65 :: (List.range (min 3 (n+1))).map (fun i => Op.back (i+1))
    before.flatMap fun xs => options.map fun x => xs++[x]

def run (n : Nat) : IO Unit := do
  let mut trials := 0
  let mut linked := 0
  let mut losses := 0
  let mut wins := 0
  for xs in traces n do
    let some v := execute [65] xs | throw <| IO.userError "start"
    for (x,i) in xs.zipIdx do
      let .back d := x | continue
      for candidate in [d+1:i+2] do
        let ys := xs.set i (.back candidate)
        unless execute [65] ys == some v do throw <| IO.userError "bytes"
        let valid := (List.range (i+1)).any fun k =>
          ancestor xs (k+1) (i+1) == parent ys (i+1)
        let mut worse := false
        let mut better := false
        for r in [:3] do
          let mode := Mode.mk n r
          for e in [i+1:n+1] do
            let old := earliest xs mode e
            let new := earliest ys mode e
            if new > old then worse := true
            if new < old then better := true
        if valid && worse then throw <| IO.userError "lost a feasible start"
        trials := trials+1
        if valid then linked := linked+1
        if worse then losses := losses+1
        if valid && better then wins := wins+1
  IO.println s!"{n},{trials},{linked},{losses},{wins}"

end WShortStudy

def main : IO Unit := do
  IO.println "bytes,farther_edges,along_chain,any_loss,within_chain_gain"
  for n in [1:7] do WShortStudy.run n
