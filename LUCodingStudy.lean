import RCompress.Formats.Brotli.Reference.UniformHeader

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "large,postfix,directNibble,tag,bits,accepted,short,rest"
  for l in [false,true] do
    let w := if l then extendedWindow else normalWindow
    for c in configs do
      let p := params l c
      let cap := p.cutoff 63
      for i in [0,cap-1,cap,p.alphabet-1] do
        if i ≥ p.alphabet then continue
        let x : Choice := ⟨w,c,⟨i,0⟩⟩
        let a := x.books 31
        let hit := (coding l).run (a++[true,false,true])
        let short := ((coding l).run a.dropLast).isSome
        let n := (hit.map (fun q => q.2.length)).getD 0
        unless hit.isSome == decide (i < cap) && !short && (!hit.isSome || n == 3) do
          throw <| IO.userError "preamble"
        IO.println s!"{l},{c.1.val},{c.2.val},{i},{a.length},{hit.isSome},{short},{n}"
