import RCompress.StudyBase

open RCompress Zstd Huffman FSE.Sparse

structure Stats where
  row : List Label := [assess 0 [] []]
  attempts : Nat := 0
  candidates : Nat := 0
  peak : Nat := 1
  peakGroup : Nat := 0
  comparisons : Nat := 0

def explore (d : Nat) (events : List Demand) : IO Stats := do
  let mut s : Stats := {}
  let mut left := events.length
  let mut need := events.countP Demand.required
  for e in events.reverse do
    left := left-1
    need := need-e.required.toNat
    let total := s.row.length*(choices d e).length
    let eligible := Frontier.eligible d left need e s.row
    let mut index := Array.replicate (4*(2^d+1)) ([] : List Label)
    let mut comparisons := 0
    for q in eligible do
      let current := index[Frontier.address q]?.getD []
      let k := current.findIdx (fun x => decide (Dominates x q))
      comparisons := comparisons + if k < current.length then k+1 else 2*current.length
      index := Frontier.put index q
    let row := Frontier.merge d left need e s.row
    let large := index.foldl (fun n ys => max n ys.length) 0
    unless row == index.toList.flatten && large ≤ 8 && row.length ≤ (policy true d).slots do
      throw <| IO.userError "fused expansion or frontier size"
    s := ⟨row,s.attempts+total,s.candidates+eligible.length,max s.peak row.length,
      max s.peakGroup large,s.comparisons + comparisons⟩
  unless s.row == Frontier.fast d 0 0 events do throw <| IO.userError "reverse step order"
  return s

def evaluate (file parser : String) (i : Nat) (xs : Bytes) : IO Unit := do
  unless Training.varied xs do return
  let b := Training.book xs
  let keys := weights b
  let events := wants keys
  let a ← explore 5 events
  let z ← explore 6 events
  let data := Frontier.send keys
  let base := send true keys
  unless base.length == data.length && readWeights data == some (keys,[]) do
    throw <| IO.userError "pruned payload mismatch"
  IO.println s!"{file},{parser},{i},{data.length},{a.attempts+z.attempts},{a.candidates+z.candidates},{max a.peak z.peak},{max a.peakGroup z.peakGroup},{data != base},{a.comparisons+z.comparisons}"

def file (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let name := (System.FilePath.mk path).fileName.getD path
  let mut left := xs
  for i in [:Group.turns xs 131072 + 1] do
    let (input,tail) := left.splitAt 131072
    left := tail
    evaluate name "identity" i input
    evaluate name "greedy" i (Group.literals (Group.greedy 65536 16) input)
    evaluate name "dp" i (Group.literals (Estimate.source 258 65536 16) input)
    (← IO.getStdout).flush

def summary (ref new : String) : IO Unit := do
  let old := (← IO.FS.lines ref).extract 1
  let latest := (← IO.FS.lines new).extract 1
  unless old.size == latest.size do throw <| IO.userError "row count"
  let mut triples := Array.replicate 5 0
  let mut changes := 0
  let mut maxGroup := 0
  let mut smaller := 0
  let mut kept := Array.replicate 3 0
  IO.println "input,parser,block,mode,bytes,extensions,peak_labels,frontier"
  for (x,y) in old.zip latest do
    let left := x.splitOn ","
    let right := y.splitOn ","
    unless left.take 3 == right.take 3 do throw <| IO.userError "workload mismatch"
    let a := left.toArray.map (fun v => v.toNat?.getD 0)
    let b := right.toArray.map (fun v => v.toNat?.getD 0)
    unless a[7]! == b[3]! && b[4]! ≤ a[9]! && b[6]! ≤ a[11]! do
      throw <| IO.userError "bound failed"
    let here := #[a[8]!,a[9]!,b[4]!,b[5]!,b[9]!]
    triples := triples.mapIdx fun j n => n+here[j]!
    if right[8]! == "true" then changes := changes+1
    if b[4]! < a[8]! then smaller := smaller+1
    maxGroup := max maxGroup b[7]!
    let key := String.intercalate "," (left.take 3)
    let choices : Array (String × Nat × Nat × Nat) :=
      #[("near",a[6]!,a[8]!,a[10]!),("exact",a[7]!,a[9]!,a[11]!),("pruned",b[3]!,b[4]!,b[6]!)]
    for i in [:choices.size] do
      let (mode,size,n,t) := choices[i]!
      let gone := choices.any fun (_,c,v,w) =>
        c ≤ size && v ≤ n && w ≤ t && (c < size || v < n || w < t)
      if !gone then kept := kept.modify i (·+1)
      IO.println s!"{key},{mode},{size},{n},{t},{!gone}"
  IO.eprintln s!"near, exact, pruned, eligible, dominance tests {triples}"
  IO.eprintln s!"different spellings {changes}, largest group {maxGroup}, fewer than near {smaller}, frontier {kept}"

def main (args : List String) : IO Unit := do
  if let ["--compare",ref,new] := args then return ← summary ref new
  IO.println "input,parser,block,bytes,attempts,feasible,peak,peak_group,different,comparisons"
  for path in args do file path
