import RCompress.Formats.Zstd.Reverse.ChoiceExecution

open RCompress LZ Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "case,width,initial,answer,bytes,issues,aliases,end1,end2,end3"
  let cases : List Bytes := [[],[1],List.replicate 7 0,[0,1,0,1,0,0,1,0],
    (List.range 12).map (fun i => UInt8.ofNat (i%3))]
  for (v,id) in cases.zipIdx do
    for w in [4,8] do
      for (rep,index) in [Zstd.initial,⟨2,2,1⟩,⟨3,2,4⟩].zipIdx do
        let q : Search.Query := ⟨⟨v,19,4,w,16⟩,rep⟩
        let out := q.task.work.solve q.engine
        unless !out.isEmpty do throw <| IO.userError "empty answer"
        for (x,j) in out.zipIdx do
          let tags := spell x
          let codes := commands 0 tags
          let price := Search.view x
          let endState := Search.last q x
          unless (payload x).length == price.1 && (Search.offer noTracks q x).next.repeats == endState &&
              x.run w q.task.work.cap [] == some v &&
              Zstd.execute (Group.ctx .rfc) rep [] (Group.pool x.tokens) v.length codes ==
                some (v,endState) do throw <| IO.userError "projection"
          let aliases := (offsets tags).countP (· ≤ 3)
          IO.println s!"{id},{w},{index},{j},{price.1},{price.2},{aliases},{endState.first},{endState.second},{endState.third}"
