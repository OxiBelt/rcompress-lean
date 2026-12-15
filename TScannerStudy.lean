import RCompress.Formats.Container.TileScanner

open RCompress RCompress.Container Tiles

def rows : Nat → List Bytes
  | 0 => [[]]
  | n+1 =>
    let tail := rows n
    [0,1,2,3,128,255].flatMap fun b => tail.map (b :: ·)

def main : IO Unit := do
  IO.println "ordering_bit,length,inputs,framed,canonical,exact_fuel,negative_fuel"
  for c in [Convention.main,.ordering] do
    let stub := initial c []
    for i in [0:stub.length] do
      for b in [0:256] do
        let other := stub.set i (UInt8.ofNat b)
        let answer := Scanner.read c other
        unless answer == Codec.reference c other && answer.isSome == (other == stub) do
          throw <| IO.userError "signature"
    for n in [0:7] do
      let mut ordinary := 0
      let mut canonical := 0
      let mut good := 0
      let mut short := 0
      let all := rows n
      for xs in all do
        let src := stub++xs
        let got := Scanner.read c src
        unless got == Codec.reference c src do throw <| IO.userError "language"
        if (Frame.parse src).isSome then ordinary := ordinary+1
        if let some ts := got then
          canonical := canonical+1
          unless Scanner.walk Scanner.collect ts.length [] xs == some ts.reverse do
            throw <| IO.userError "bound"
          good := good+1
          unless ts.isEmpty do
            unless (Scanner.walk Scanner.collect (ts.length-1) [] xs).isNone do
              throw <| IO.userError "early"
            short := short+1
      IO.println s!"{c == .ordering},{n},{all.length},{ordinary},{canonical},{good},{short}"
