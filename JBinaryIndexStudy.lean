import RCompress.Algorithms.Waves.ProbeAddress

open RCompress.LZ.Wave.Joint.Probe Normal.DP

def main : IO Unit := do
  IO.println "n,entries,lookups,longest_gap"
  for n in [:14] do
    let mut calls := 0
    let mut peak := 0
    for m in [:2^n] do
      let xs := subset n m
      for j in xs do
        let k := clear m j
        unless k < m && subset n k == xs.erase j do throw <| IO.userError "address"
        peak := max peak (m-k)
        calls := calls+1
    unless 2*calls == n*2^n && subset n (2^n-1) == edges n do throw <| IO.userError "all"
    IO.println s!"{n},{2^n},{calls},{peak}"
