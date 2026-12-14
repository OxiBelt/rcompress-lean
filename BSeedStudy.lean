import RCompress.Algorithms.BudgetFields

open RCompress Brotli Resize Retention

namespace BSeedStudy

def keeps (a d b k : Nat) (xs : List Site) : Bool :=
  xs.all fun s => decide (address d a s = address k b s)

def row (a d : Nat) (sites : Array Site) : IO Unit := do
  let mut requests := 0
  let mut possible := 0
  let mut movable := 0
  let mut wordCount := 0
  let mut single := 0
  let mut slim := 0
  let mut base := 0
  let mut locked := 0
  for x in sites do
    for y in sites do
      let xs := [x,y]
      let opt := accumulate a d xs
      if opt.fixed then locked := locked+1
      unless opt.words == Words.absent do wordCount := wordCount+1
      unless Retention.unpack opt.pack == opt && accumulate a d [y,x,x] == opt do
        throw <| IO.userError "merge"
      for b in [:13] do
        let hits := (List.range (d+1)).filter fun k => keeps a d b k xs
        let key := opt.least a d b
        requests := requests+1
        if hits.head? != key then throw <| IO.userError s!"budget {a},{d},{b} {repr xs}"
        if let some k := key then
          possible := possible+1
          if hits.length == 1 then single := single+1
          if k < d then slim := slim+1
          if k < d && opt.words != Words.absent then movable := movable+1
          if b == a && k < d then base := base+1
  IO.println s!"{a},{d},{sites.size*sites.size},{wordCount},{locked},{requests},{possible},{single},{slim},{base},{movable}"

def mainCheck : IO Unit := do
  let top := 2^62-16
  for w in [1008,2^24-16,top] do
    for d in [0,1,1008,top] do
      let xs : List Site := [⟨w+1,w⟩,⟨w+1,w+d⟩,⟨2^128,w+d+1⟩]
      let x := accumulate w d xs
      unless Retention.unpack x.pack == x && x.least w d w == some d do
        throw <| IO.userError "large"
  let sites : Array Site := ((List.range 9).flatMap fun p =>
    (List.range 12).map fun d => Site.mk p (d+1)).toArray
  IO.println "window,dictionary,traces,words,fixed,queries,valid,unique,trimmed,same_window,word_exchange"
  for a in [:7] do
    for d in [:7] do
      row a d sites

end BSeedStudy

def main : IO Unit := BSeedStudy.mainCheck
