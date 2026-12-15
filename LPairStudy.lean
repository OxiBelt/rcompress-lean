import RCompress.Formats.Container.ValidatedSink

open RCompress RCompress.Container RCompress.Container.Stream

def main : IO Unit := do
  IO.println "ordering_bit,padding,body_cap,callback_limit,frames,cuts,structure,consumer_refusal,after_cap"
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      let p : Profile := ⟨c,pad⟩
      for (cap,n) in [(0,8),(2,8),(16,1),(16,8),(128,4),(full,0),(full,1),(full,8)] do
        let mut cuts := 0
        let mut wire := 0
        let mut refused := 0
        let mut passed := 0
        let cases := LayoutTests.files p
        let h := FrameTest.limited n
        for (_,xs) in cases do
          let batch := inspect p xs
          let expected := batch.bind fun f => if Sink.allowed cap f then h.process f else none
          if batch.isSome then wire := wire+1
          if (batch.bind h.process).isNone && batch.isSome then refused := refused+1
          if expected.isSome then passed := passed+1
          for i in [0:xs.length+1] do
            let pieces := [[],xs.take i,[],xs.drop i]
            let out := (h.checked p).packets cap pieces
            unless out == expected && (collect.checked p).packets full pieces == batch do
              throw <| IO.userError "fusion"
            cuts := cuts+1
        IO.println s!"{c == .ordering},{pad},{cap},{n},{cases.length},{cuts},{wire},{refused},{passed}"
