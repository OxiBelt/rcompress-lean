import RCompress.Formats.Deflate.Learned.LearnedSkipping

open RCompress LZ Wave Wave.Local.Skip Deflate Deflate.Learned

def main : IO Unit := do
  let h := List.replicate 15 (0 : UInt8)
  let data := [List.replicate 36 (0 : UInt8), h++[1]++h]
  let models := [trained [],trained [.copy 1 3],trained [.copy 1 5,.copy 3 14],
    trained [.lit 0,.copy 2 7],Learned.dense]
  IO.println "case,book,window,rows,stepped,jumps,skipped,final"
  for (v,id) in data.zipIdx do
    for (b,k) in models.zipIdx do
      let r : Learned.Request := ⟨h,v,7,3,4,16⟩
      let p := Reach.plan b .paired r
      let levels := ladder p.support 6
      let mut q : Reach.State := Cache.init p.window
      let mut control : Quote.Index := .init p.window
      let mut d := 0
      let mut calls := 0
      let mut jumps := 0
      let mut finalRow := 0
      for _ in [:v.length+1] do
        if d > v.length then break
        let k := if d = 0 then 0 else longest q.marks (v.length+1-d) levels
        if k > 0 then
          for j in [:k] do
            let xs := p.advance (d+j) control
            unless xs.isEmpty do throw <| IO.userError "nonempty"
            control := control.push xs
          q := q.blank k
          jumps := jumps+1
          finalRow := 0
          d := d+k
        else
          let xs := p.build d q
          unless xs == p.advance d control do throw <| IO.userError "difference"
          control := control.push xs
          q := q.put d xs
          calls := calls+1
          finalRow := xs.length
          d := d+1
        unless q.marks == control.marks do throw <| IO.userError "mask"
        for age in [1:min p.window d+1] do
          unless q.read d age == control.rows.read [] age do throw <| IO.userError "replay"
      unless d == v.length+1 do throw <| IO.userError "position"
      IO.println s!"{id},{k},{p.window},{d},{calls},{jumps},{d-calls},{finalRow}"
