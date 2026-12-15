import RCompress.Formats.Gzip.ValidationPrefix

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check General

def questions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (questions n).flatMap fun xs => [3::xs,4::xs,5::xs,6::xs,7::xs]

def cuts : IO Nat := do
  let mut tested := 0
  for n in [:8] do
    for xs in questions n do
      let positions := xs.zipIdx.filter fun p => p.1 == 5 || p.1 == 6
      unless charge 0 3 xs == positions.length &&
          charge 0 3 xs+(outside 0 3 xs).length == n do throw <| IO.userError "count"
      for (site,i) in positions do
        let pre := xs.take i
        unless charge 0 3 (pre++[site]) == charge 0 3 pre+1 do
          throw <| IO.userError "cut"
        tested := tested+1
  return tested

def main : IO Unit := do
  let schedules ← cuts
  IO.println "low,order,requests_before,inside_before,free_exterior,comparison_sites,cut_checks"
  for low in [0,1,13,127,250,251] do
    let l := UInt8.ofNat low
    let a := (bytes (Fan.layout l 0)).toArray
    let cost := amount l 255
    let offered := Fan.inner l
    for (name,probes) in [("forward",offered),("reverse",offered.reverse),
        ("rotate",offered.drop 111++offered.take 111)] do
      let pre := [1,2,1,2] ++ probes.take 764
      let j := probes.getLast?.getD 0
      let pos := (j-4-low)%256
      let b := a.set! j (if pos == 1 then 0 else if pos == 2 then 251 else 255)
      let free := side 0 cost a.size
      let price := charge 0 cost (pre++free)
      unless price == 764 && !Check.region b 0 b.size &&
          (pre++free).all (fun i => a[i]? == b[i]?) &&
          inside 0 cost j && !pre.contains j do throw <| IO.userError "unseen change"
      IO.println s!"{low},{name},{pre.length},{price},{free.length},{probes.length},{schedules}"
