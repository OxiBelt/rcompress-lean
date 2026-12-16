import RCompress.Formats.Zstd.Reverse.AnchorFrequency

open RCompress Zstd Backward.Anchor

def allWords (ds : List Nat) : Nat → List (List Request)
  | 0 => [[]]
  | n+1 =>
    let suffixes := allWords ds n
    ds.flatMap fun d => [0,1].flatMap fun l => suffixes.map (Request.mk l d :: ·)

def main : IO Unit := do
  IO.println "d,n,total,predicted,accepted"
  for d in [1:7] do
    let ds := List.range' 1 d
    for n in [:5] do
      let everyWord := allWords ds n
      let kept := words ds initial n
      let predicted := (2*d-1)^n
      unless kept.length == predicted && kept.all (clean initial) &&
          everyWord.countP (clean initial) == predicted do
        throw <| IO.userError "frequency"
      IO.println s!"{d},{n},{everyWord.length},{predicted},{kept.length}"
