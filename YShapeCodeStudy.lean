import RCompress.Formats.Zstd.Reverse.BoundarySpace

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "distances,all_tags,restricted,step_tests,live,step_keys"
  for n in [1,2,3,4,5] do
    let values := List.range' 1 n
    let f := none :: values.map some
    let keys := f.flatMap fun x => f.flatMap fun y => f.map fun z => Cube.mk x y z
    let mut restricted := 0
    let mut tests := 0
    let mut live := 0
    let mut outputs := []
    for q in keys do
      for k in [Link.same,.firstPair,.lastPair,.minus] do
        let s : Packed := some (q,k)
        if Kinded q k then restricted := restricted+1
        for d in values do
          for v in [1,2,3,d+3] do
            let out := Backward.advance (.copy d 3) v s
            tests := tests+1
            if let some (cube,tag) := out then
              unless Kinded cube tag do throw <| IO.userError "forced"
              live := live+1
              outputs := out::outputs
    IO.println s!"{n},{4*keys.length},{restricted},{tests},{live},{outputs.eraseDups.length}"
