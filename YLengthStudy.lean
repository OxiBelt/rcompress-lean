import RCompress.Formats.Zstd.Reverse.ShortestDemand

open RCompress LZ Zstd Backward

namespace YLengthStudy

def paths : Nat → List (List Tagged)
  | 0 => [[]]
  | d+1 =>
    let edges : List Tagged := (.lit 0,0)::([1,2].flatMap fun v =>
      [1,2,3,v+3].map fun tag => (.copy v 3,tag))
    (paths d).flatMap fun xs => edges.map (·::xs)

end YLengthStudy

def main : IO Unit := do
  IO.println "index,fields,extra,paths,queries,positive"
  let menu := Alphabet.menu [1,2]
  let answers := (List.range 5).flatMap fun d =>
    (YLengthStudy.paths d).filterMap fun xs =>
      (Backward.compile xs).map fun k => (k,Backward.Cost.copies xs,xs.length,Backward.Cost.span xs)
  for (key,id) in menu.zipIdx do
    let (q,k) := key
    let candidates := (answers.filter (fun v => v.1 == key)).map (·.2)
    let prices := candidates.eraseDups
    let a := Backward.Cost.slots q
    let b := Backward.Cost.tokens q k
    let c := Backward.Cost.bytes q k
    let mut positive := 0
    for m in [:4] do
      for t in [:5] do
        for n in [:11] do
          let brute := prices.any fun (x,y,z) => x ≤ m && y ≤ t && z ≤ n
          unless brute == decide (a ≤ m ∧ b ≤ t ∧ c ≤ n) do
            throw <| IO.userError "attainment"
          if brute then positive := positive+1
    IO.println s!"{id},{a},{b-a},{candidates.length},220,{positive}"
