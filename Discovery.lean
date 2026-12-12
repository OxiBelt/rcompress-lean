import RCompress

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

def main : IO Unit := do
  copies
  exact
  scans
