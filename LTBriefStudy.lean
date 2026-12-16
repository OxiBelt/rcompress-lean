import RCompress.Formats.Brotli.Scalars.MatchCampaign

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "word,mode,query,trials,hits,scalarGroups,tailBytes,treeLeaves,joins,maxDepth,predictions"
  let words : List Bytes := [List.replicate 31 97,
    (List.replicate 15 [192,123]).flatten ++ [224],
    (List.replicate 7 [240,255,65,234]).flatten ++ [240,240,240],
    List.replicate 31 255,
    [224,1,255,192,222,240,44,1,2,91,193,97,231]]
  for (xs,i) in words.zipIdx do
    for every in [false,true] do
      for kind in [:6] do
        let mut hits := 0
        let mut checks := 0
        let mut tail := 0
        let mut cnt := 0
        let mut joins := 0
        let mut depth := 0
        for d in [:128] do
          let orig := applyShift every (d*307) xs
          let ys := match kind with
            | 0 => orig
            | 1 => orig.set 0 129
            | 2 => orig.set (xs.length/2) 128
            | 3 => orig.set (xs.length-1) 255
            | 4 => orig.dropLast
            | _ => orig.reverse
          let selected := inferShift every xs ys
          for m in [Method.predict,.cached,.streamed,.balanced] do
            unless m.lookup every xs ys == selected do throw <| IO.userError "query"
          let k := Mask.cost every .any xs ys
          let t := Mask.tree every xs ys
          if selected.isSome then hits := hits+1
          checks := checks+k.pairs
          tail := tail+k.suffix
          cnt := cnt+t.leaves.length
          joins := joins+t.work
          depth := max depth t.depth
        IO.println s!"{i},{every},{kind},128,{hits},{checks},{tail},{cnt},{joins},{depth},128"
