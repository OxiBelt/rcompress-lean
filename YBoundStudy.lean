import RCompress.Formats.Zstd.Reverse.PackedRepeatKeys

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "distance,terminal,states,live,inside,derived_outside"
  for d in [1,2,4,9,127,131071] do
    let fields := [none,some d,some 1]
    let patterns : List Cube := fields.flatMap fun x => fields.flatMap fun y =>
      fields.map fun z => ⟨x,y,z⟩
    let values := [d,1]
    for v in [1,2,3,d+3] do
      let mut total := 0
      let mut live := 0
      let mut checks := 0
      let mut above := 0
      for p in patterns do
        for k in [Link.same,.firstPair,.lastPair,.minus] do
          let old : Packed := some (p,k)
          let next := Backward.advance (.copy d 3) v old
          total := total+1
          unless expand next == (expand old).prepend (.copy d 3) v do
            throw <| IO.userError "update"
          if let some (q,_) := next then
            live := live+1
            let stored := [q.first,q.second,q.third].filterMap id
            unless stored.all values.contains do throw <| IO.userError "domain"
            checks := checks+stored.length
            if let some r := (expand next).fresh then
              if let some x := r.first then
                if !values.contains x then above := above+1
      IO.println s!"{d},{v},{total},{live},{checks},{above}"
