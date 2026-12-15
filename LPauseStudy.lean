import RCompress.Formats.Container.FramePauses

open RCompress RCompress.Container RCompress.Container.Stream

def main : IO Unit := do
  IO.println "case,ordering_bit,allow_padding,bytes,prefixes,boundaries,validated,inside,header,failed"
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      let p : Profile := ⟨c,pad⟩
      for (label,source) in LayoutTests.files p do
        let mut bounds := 0
        let mut accepted := 0
        let mut partialWord := 0
        let mut header := 0
        let mut failed := 0
        for i in [0:source.length+1] do
          let xs := source.take i
          let packets := [xs.take (i/2),[],xs.drop (i/2)]
          let ref := Frame.parse xs
          let paused := collect.paused full packets
          let mut output : Option Frame := none
          match paused with
          | none => failed := failed+1
          | some (.header _) => header := header+1
          | some (.words (.inside ..)) => partialWord := partialWord+1
          | some (.words (.boundary (pos,(flags,rev)))) =>
            bounds := bounds+1
            unless pos == i do throw <| IO.userError "position"
            output := some ⟨flags,rev.reverse⟩
          unless output == ref do throw <| IO.userError "phase"
          if (inspect p xs).isSome then accepted := accepted+1
        IO.println s!"{label},{c == .ordering},{pad},{source.length},{source.length+1},{bounds},{accepted},{partialWord},{header},{failed}"
