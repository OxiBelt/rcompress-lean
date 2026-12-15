import RCompress.Formats.Container.VarintFeed

open RCompress RCompress.Wire Varint.Stream Varint.Stream.Trials

namespace VLexStudy

def run (k : Nat) (label : String) (words : List Bytes) : IO Unit := do
  let mut splits := 0
  let mut calls := 0
  let mut need := 0
  let mut reject := 0
  let mut accept := 0
  for xs in words do
    let full := scanner.feed scanner.start xs
    let work := scanner.calls scanner.start xs
    calls := calls + work
    unless Scanner.finish full == spec xs && work ≤ 9 && work+full.2.length == xs.length do
      throw <| IO.userError "value, spelling, cursor or count"
    match full.1 with
    | .need a =>
      need := need+1
      unless a == xs && label == "truncated" do throw <| IO.userError "short"
    | .reject =>
      reject := reject+1
      unless label == "overflow" && work == 9 do throw <| IO.userError "reject"
    | .accept (n,a) =>
      accept := accept+1
      unless n < 2^63 && work == k+1 && a.length == work do throw <| IO.userError "accepted"
    for i in [0:xs.length+1] do
      for j in [i:xs.length+1] do
        let z := packets (xs.take i) ((xs.drop i).take (j-i)) (xs.drop j)
        unless z == full do throw <| IO.userError "split"
        splits := splits+1
  IO.println s!"{label},{k},{words.length},{accept},{need},{reject},{calls},{splits}"

end VLexStudy

def main : IO Unit := do
  IO.println "family,high_groups,inputs,accepted,waiting,rejected,total_steps,three_packets"
  for k in [0:9] do
    for (label,words) in inputs k do VLexStudy.run k label words
  VLexStudy.run 9 "overflow" overflow
