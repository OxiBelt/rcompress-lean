import RCompress.Formats.Zstd.Reverse.CompleteDomains

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "distances,codes,source_bytes,steps,all_free,fresh_impossible"
  for ds in [[1],[1,4],[1,4,8],[1,2,3,4],[3,7,8,255,131071],List.range' 1 8] do
    let keys := Alphabet.menu ds
    let mut used := 0
    let mut tokens := 0
    let mut noneCount := 0
    let mut closed := 0
    for (q,k) in keys do
      let path := Construct.make (ds.headD 1) q k
      let found := Backward.compile path
      let n := (path.map (fun x => x.1.size)).sum
      unless found == some (q,k) && n ≤ 12 && path.length ≤ 6 &&
          path.all (fun x => match x.1 with
            | .lit _ => true
            | .copy d _ => ds.contains d) do throw <| IO.userError "construct"
      used := used+n
      tokens := tokens+path.length
      if q == Backward.any then noneCount := noneCount+1
      if (expand found).fresh.isNone then closed := closed+1
    IO.println s!"{ds.length},{keys.length},{used},{tokens},{noneCount},{closed}"
