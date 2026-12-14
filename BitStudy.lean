import RCompress.StudyBase

open RCompress LZ Zstd

def binary (n : Nat) : IO Unit := do
  let full := BitPath.full 31
  let mut count := 0
  let mut different := 0
  let mut selected := 0
  let mut wireWins := 0
  let mut maxWin := 0
  let mut bitWins := 0
  let mut total := 0
  let mut maxSize := 0
  for xs in Experiments.words n do
    let g := Estimate.graph 131072 31 131071 xs
    let chosen := full.tokens xs
    let earlier := (Estimate.source 131072 31 131071).tokens xs
    let bits := BitPath.score chosen
    let before := BitPath.score earlier
    let level := BitPath.view (BitPath.build g 131071) 0
    let all := enumerate Group.limits [] xs
    unless all.all (fun ts => bits ≤ BitPath.score ts) do
      throw <| IO.userError s!"exact price error at {repr xs}"
    let raw := (selectBlock true xs).payload.length
    let now := min raw (Estimate.serialized chosen)
    let old := min raw (Estimate.serialized earlier)
    if n < 32 then
      let exact := min raw (Estimate.trial Estimate.oracle xs)
      unless now == exact do throw <| IO.userError s!"selected block loss at {repr xs}"
    if chosen != earlier then different := different+1
    if now < raw then selected := selected+1
    if now < old then wireWins := wireWins+1
    if bits < before then bitWins := bitWins+1
    maxWin := max maxWin (before-bits)
    maxSize := max maxSize level.length
    total := total+all.length
    count := count+1
  IO.println s!"{n},{count},{total},{different},{bitWins},{maxWin},{wireWins},{selected},{maxSize}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let last := (args.head?.bind String.toNat?).getD 9
  IO.println "n,words,parses,changed,bit_wins,max_bit_win,byte_wins,compressed,peak_start"
  for i in [:last+1] do binary i
