import RCompress.Formats.Container.FooterCarry

open RCompress RCompress.Container RCompress.Container.Stream RCompress.Container.Stream.Tail.Sweep

def main : IO Unit := do
  IO.println "padding_after,chunks,lists,permitted,invalid,echo_seen"
  for flexible in [false,true] do
    let p : Profile := { paddingAfterFooter := flexible }
    for n in [0:7] do
      let mut total := 0
      let mut permitted := 0
      let mut invalid := 0
      let mut repeated := 0
      for vs in strings n do
        let chunks := vs.map Chunk.make
        let cs := locate 5 chunks
        let len := endOffset 5 chunks
        let t := cs.foldl (Tail.step p) Tail.start
        unless t == Tail.summary p cs && t.echo == cs.findSome? Located.echo &&
            [(len,0),(len,5),(1,5)].all (fun (size,ptr) =>
              t.foot.permits size ptr == reference p cs size ptr) do
          throw <| IO.userError "footer or echo"
        total := total+1
        if t.foot.permits len 0 then permitted := permitted+1
        if t.foot == .invalid then invalid := invalid+1
        if t.echo.isSome then repeated := repeated+1
      IO.println s!"{flexible},{n},{total},{permitted},{invalid},{repeated}"
