import RCompress.StudyBase

open RCompress LZ Experiments

def widths : List Nat := [1,4,8,16,32,64]

def localBits : Token → Nat
  | .lit _ => 8
  | .copy _ _ => 12

def sameSet (a b : List Cost) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

def exact : IO Unit := do
  IO.println "width,words,all_paths,retained_paths,frontier_points"
  for w in widths do
    let words := boundedWords 10
    let mut raw := 0
    let mut kept := 0
    let mut points := 0
    for s in words do
      let all := enumerate small [] s
      let rest := paths (fused small w) [] s s.length
      let score := bill (directCharge localBits w)
      let front := frontier (all.map score)
      unless sameSet front (frontier (rest.map score)) do
        throw <| IO.userError s!"frontier mismatch {s} width {w}"
      raw := raw + all.length
      kept := kept + rest.length
      points := points + front.length
    IO.println s!"{w},{words.length},{raw},{kept},{points}"

def bytes (length : Nat) (f : Nat → Nat) : Bytes :=
  (List.range length).map fun i => UInt8.ofNat (f i)

def samples : List (String × Bytes × Bytes) := [
  ("run", List.replicate 512 0, List.replicate 258 0),
  ("period7", bytes 512 (· % 7), bytes 258 (fun i => (512+i) % 7)),
  ("near_miss", List.replicate 512 0, List.replicate 257 0 ++ [1]),
  ("no_match", List.replicate 512 0, List.replicate 258 1),
  ("two_sources", bytes 512 (· % 251), bytes 258 (fun i => (10+i) % 251))]

def scans : IO Unit := do
  IO.println "workload,width,length,available,visits,probes,retained"
  for (name,h,s) in samples do
    for w in widths do
      for n in [3,17,258] do
        let r := probe small w h s n
        IO.println s!"{name},{w},{n},{h.length},{r.visits},{r.probes},{r.keep.length}"

def copies : IO Unit := do
  let mut tests := 0
  for d in [1,2,3,4,7,8,15,16,31,32,63,64,127,128,257,258] do
    let h := bytes d (· % 251)
    for n in [0,1,3,d-1,d,d+1,2*d+1,258] do
      let ref := scalar h d n
      for w in widths do
        let v := min d w
        let ds := schedule v n
        let gs := schedule w n
        unless ds.length == rounds v n && gs.length == rounds w n &&
            direct h d ds == ref && vectorCopy h d n w == ref do
          throw <| IO.userError s!"wave mismatch {d} {n} {w}"
        tests := tests + 1
  IO.println s!"checked {tests} direct and periodic schedules against scalar"

open RCompress.LZ.Exchange

def mixedOracle : IO Unit := do
  let mut checked := 0
  let mut problems := 0
  for b in [1:9] do
    for a in [1:b+1] do
      let h := bytes a (· % 251)
      for n in [:9] do
        let schedules := allTilings a b n
        checked := checked + schedules.length
        let counts := schedules.map count
        for (u,v) in [(0,0),(1,0),(0,1),(1,1),(1,2),(2,3),(3,7),(7,3)] do
          problems := problems + 1
          let ops := synthesize a b n u v
          let got := work u v (count ops)
          unless (counts.map (work u v)).min? == some got &&
              execute h a ops == scalar h a n do
            throw <| IO.userError s!"mixed oracle mismatch {a} {b} {n} {u} {v}"
          for setup in [1,2,8] do
            let tuned := render a b n (tune a b n u v setup)
            let price := penalty u v setup
            unless (counts.map price).min? == some (price (count tuned)) do
              throw <| IO.userError s!"setup mismatch {a} {b} {n} {u} {v} {setup}"
  IO.println s!"{checked} ordered tilings, {problems} mixed optimization problems passed"

def mixedSurvey : IO Unit := do
  IO.println "direct_price,indexed_price,width,cases,strict_wins,wins_after_one_extra_unit,max_saving"
  for (u,v) in [(1,1),(1,2),(2,3),(3,7)] do
    for w in widths do
      let mut wins := 0
      let mut robust := 0
      let mut margin := 0
      for d in [1:w+1] do
        for n in [3:259] do
          let fixed := min (rounds d n * u) (rounds w n * v)
          let bestCost := mixWork w u v n d
          unless bestCost ≤ fixed do throw <| IO.userError "invalid optimum"
          if bestCost < fixed then wins := wins + 1
          if bestCost + 1 < fixed then robust := robust + 1
          margin := max margin (fixed - bestCost)
      IO.println s!"{u},{v},{w},{256*w},{wins},{robust},{margin}"

open RCompress.Zstd

def requestsOf : Nat → List (List Request)
  | 0 => [[]]
  | n+1 =>
    let choices := [0,1].flatMap fun l =>
      [1,2,3,4,5,7,8,9].map fun d => Request.mk l d
    (requestsOf n).flatMap fun qs => choices.map (· :: qs)

def offsets : IO Unit := do
  IO.println "requests,inputs,assignments,labels,maximum_labels,first_alias_losses,max_bit_gap"
  for n in [:5] do
    let cases := requestsOf n
    let mut raw := 0
    let mut total := 0
    let mut peak := 0
    let mut losses := 0
    let mut gap := 0
    for qs in cases do
      let all := assignments initial qs
      let live := (DP.run Nat.log2 initial qs).labels
      let costs := all.map extraPrice
      raw := raw + all.length
      total := total + live.length
      peak := max peak live.length
      for x in live do
        unless (all.any fun (vs, s) => vs == x.rev.reverse && s == x.state) &&
            ((all.filter fun a => a.2 == x.state).map extraPrice).min? == some x.cost do
          throw <| IO.userError s!"unsupported label on {repr qs}"
      for (_,s) in all do
        unless live.any (fun x => x.state == s) do
          throw <| IO.userError s!"missing state on {repr qs}"
      if let (some first, some opt) := (costs.head?, costs.min?) then
        if opt < first then
          losses := losses + 1
          gap := max gap (first - opt)
    IO.println s!"{n},{cases.length},{raw},{total},{peak},{losses},{gap}"

open RCompress.Zstd.FSE

def indexSurvey : IO Unit := do
  IO.println "table,states,symbols,problems,scan_predicate_tests,index_source_visits,index_positions"
  for (name,t,alphabet) in [("LL", llTable,36),("ML",mlTable,53),("OF",ofTable,29)] do
    let mut reads := 0
    let mut storage := 0
    for s in [:alphabet] do
      unless t.checkLayout s do throw <| IO.userError s!"invalid layout {name} {s}"
      let idx := t.compileOne s
      storage := storage + idx.states.size
      for y in [:t.cells.size] do
        let some (x,bits) := idx.lookup y | throw <| IO.userError "missing transition"
        reads := reads + x+1
        unless t.linear s y == some (x,bits) && t.step x (bits ++ [true]) == some (s,y,[true]) do
          throw <| IO.userError s!"inverse mismatch {name} {s} {y}"
    let cases := t.cells.size * alphabet
    IO.println s!"{name},{t.cells.size},{alphabet},{cases},{reads},{cases},{storage}"

def wireSweep : IO Unit := do
  IO.println "first_distance,last_distance,cases,wins,ties,bytes_saved,maximum_saving"
  for (a,b) in [(5,8),(9,16),(17,32),(33,64)] do
    let mut wins := 0
    let mut total := 0
    let mut peak := 0
    for d in [a:b+1] do
      for k in [3:259] do
        let old : List Sequence := [⟨d+1,d+3,k⟩,⟨0,d+4,k⟩,⟨0,1,k⟩,⟨0,d+3,k⟩]
        let some new := Seq.rewrite initial old | throw <| IO.userError "no repeat assignment"
        let some x := Seq.standard old | throw <| IO.userError "old encoding failed"
        let some y := Seq.standard new | throw <| IO.userError "new encoding failed"
        unless y.length ≤ x.length do throw <| IO.userError "repricing regression"
        if y.length < x.length then wins := wins + 1
        peak := max peak (x.length-y.length)
        total := total + (x.length-y.length)
    let cases := (b+1-a)*256
    IO.println s!"{a},{b},{cases},{wins},{cases-wins},{total},{peak}"

def main : IO Unit := do
  copies
  exact
  scans
  mixedOracle
  mixedSurvey
  offsets
  indexSurvey
  wireSweep
