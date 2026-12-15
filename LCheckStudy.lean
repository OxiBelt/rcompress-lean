import RCompress.Formats.Container.PacketLayout

open RCompress RCompress.Container RCompress.Container.Stream
open RCompress.Container.Stream.LayoutTests

def main : IO Unit := do
  IO.println "ordering_bit,allow_pad,case,bytes,original,packet_tests,truncations_accepted,flips_accepted"
  for other in [false,true] do
    for pad in [false,true] do
      let p : Profile := ⟨if other then .ordering else .main,pad⟩
      for (label,xs) in files p do
        let mut trunc := 0
        let mut flips := 0
        unless conforms p xs (xs.map (fun b => [b])) do throw <| IO.userError "bytewise"
        for i in [0:xs.length+1] do
          let a := xs.take i
          unless conforms p xs [a,[],xs.drop i] do throw <| IO.userError "split"
          if i < xs.length then
            unless conforms p a [a] do throw <| IO.userError "truncation"
            if (inspect p a).isSome then trunc := trunc+1
            for j in [0:8] do
              let ys := xs.modify i (· ^^^ (1 <<< UInt8.ofNat j))
              unless conforms p ys [ys.take i,ys.drop i] do throw <| IO.userError "bit"
              if (inspect p ys).isSome then flips := flips+1
        let ok := (inspect p xs).isSome
        IO.println s!"{other},{pad},{label},{xs.length},{ok},{10*xs.length+2},{trunc},{flips}"
