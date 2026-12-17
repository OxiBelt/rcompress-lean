import RCompress.Algorithms.Checkpoint.CheckpointWord

namespace Experiments.NFWordStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "history,reach,bits,capacity,checked,largest"
  let p := Limits.mk 8 1 64
  for n in [2,4,8] do
    for r in [0,1,2,3,4,8] do
      let ts := [Token.copy n 1]
      let width := Checkpoint.bits n r ts
      let cap := 2^width
      let trials := if width ≤ 16 then cap else 512
      for i in [0:trials] do
        let j := i*(cap-1)/(trials-1)
        let h := representative n r ts j
        let g := expandCode n r ts j
        unless h.length == n && code n r ts h == j &&
            observe p r h ts == observe p r g ts do throw <| IO.userError "rank inverse"
      IO.println s!"{n},{r},{width},{cap},{trials},{cap-1}"

end Experiments.NFWordStudy
