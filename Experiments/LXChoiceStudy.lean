import RCompress.Formats.Shared.Search.EarliestBinding

namespace Experiments.LXChoiceStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def data (i : Nat) : List Bytes :=
  (List.range (i%5)).map fun j => [UInt8.ofNat ((7*i+j)%29),UInt8.ofNat (i%3)]

def shelf (part : List Bytes) : Shelf :=
  ⟨part.length,fun out => (List.range part.length).find? (fun i => part[i]? == some out)⟩

def run : IO Unit := do
  IO.println "shelves,rotation,slots,queries,hits,duplicates"
  for n in [0,1,2,4,7,15,32,63,64] do
    for r in [0,1,3,19,64] do
      let banks := (List.range n).map fun i => data ((i+r)%n)
      let flat := banks.flatten
      let ss := banks.map shelf
      let mut ok := 0
      for i in [:90] do
        let out := [UInt8.ofNat (i/3),UInt8.ofNat (i%3)]
        let a := Length.first out ss
        unless a == (shelf flat).ask out do throw <| IO.userError "position"
        if a.isSome then ok := ok+1
      IO.println s!"{n},{r},{flat.length},90,{ok},{flat.length-ok}"

end Experiments.LXChoiceStudy
