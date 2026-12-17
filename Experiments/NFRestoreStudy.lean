import RCompress.Algorithms.Checkpoint.SparseCheckpoint

namespace Experiments.NFRestoreStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "source,reach,replays,liveBytes,materializedBytes,mutations"
  let p := Limits.mk 128 1 64
  for n in [0,1,3,4,9,31,64,128,129] do
    let h := (List.range n).map (fun i => (i*71+3).toUInt8)
    for r in [0,1,2,8,16,32,64,128] do
      let mut live := 0
      let mut material := 0
      let mut count := 0
      let mut changed := 0
      for d in [0,1,2,4,8,16,32,64,128] do
        let ts := if d == 0 then [Token.lit 37] else [Token.copy d 3,Token.copy d 3]
        if let some res := observe p r h ts then
          let ys := key n r ts h
          let g := rebuild n r ts ys
          unless key n r ts g == ys && observe p r g ts == some res &&
              g.length == Checkpoint.span n r ts do throw <| IO.userError "joint replay"
          count := count+1
          live := live+ys.length
          material := material+g.length
          for i in [0:ys.length] do
            let z := ys.set i (ys[i]?.getD 0 + 1)
            unless observe p r (rebuild n r ts z) ts != some res do
              throw <| IO.userError "hidden mutation"
            changed := changed+1
      IO.println s!"{n},{r},{count},{live},{material},{changed}"

end Experiments.NFRestoreStudy
