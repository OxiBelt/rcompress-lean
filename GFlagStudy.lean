import RCompress.Formats.Gzip.GFlagModel

open RCompress Gzip Gzip.Subfields
namespace GFlagStudy

def candidates (n : Nat) : List (List Subfield) :=
  if n == 0 then [[]] else
    (List.range (n-3)).attach.flatMap fun ⟨k,h⟩ =>
      (candidates (n-4-k)).map (⟨17,23,List.replicate k 2⟩::·)
termination_by n
decreasing_by have := List.mem_range.mp h;omega

def test (n : Nat) : IO Unit := do
  let rows := candidates n
  let mut attempts := 0
  let mut cost := 0
  let mut previous := 0
  let mut rejected := 0
  let mut certificate := 0
  for xs in rows do
    let raw := bytes xs
    let marks := Check.controls 0 xs
    unless raw.length == n && Check.accept raw && marks.length == 3*xs.length do
      throw <| IO.userError "layout"
    for i in [:n] do
      let mut changed := false
      for j in [:256] do
        let alt := raw.set i (UInt8.ofNat j)
        let a := (7::alt++[103]).toArray
        let ok := Check.accept alt
        let reads := Check.reads a 1 n
        let full := probes a 1 n
        unless Check.region a 1 n == ok && Check.run alt.toArray 0 n == ok &&
            4*reads == 3*full && reads ≤ 3*(n/4) do throw <| IO.userError "validation"
        attempts := attempts+1
        cost := cost+reads
        previous := previous+full
        if !ok then
          changed := true
          rejected := rejected+1
      unless changed == marks.contains i do throw <| IO.userError "dependence"
      if changed then certificate := certificate+1
  IO.println s!"{n},{rows.length},{attempts},{rejected},{previous},{cost},{certificate}"

end GFlagStudy

def main : IO Unit := do
  IO.println "bytes,layouts,substitutions,rejected,full_reads,check_reads,essential"
  for n in [:16] do GFlagStudy.test n
  for n in [1,2,3,4,17,256,65535,65536] do
    let a := (List.replicate n (0 : UInt8)).toArray
    unless !Check.region a 0 n && !Check.region a 1 n do throw <| IO.userError "refusal"
