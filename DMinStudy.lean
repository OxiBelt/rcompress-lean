import RCompress.Formats.Deflate.TariffMinimum

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse
namespace DMinStudy
open Trial Box

def subsets : List Mask → Nat → List (List Mask)
  | _,0 => [[]]
  | [],_+1 => []
  | m::ms,n+1 => subsets ms (n+1) ++ (subsets ms n).map (m :: ·)

def test (n : Nat) : IO Unit := do
  let menus := subsets classes n
  let mut best := alternatives.length
  let mut identified := 0
  let mut singles : Std.HashSet Nat := {}
  for menu in menus do
    let rest := menu.foldl keep (List.range alternatives.length)
    let direct := (List.range alternatives.length).filter fun i =>
      menu.all fun q => q.contains i
    unless rest == direct do throw <| IO.userError "mask"
    if let [i] := rest then singles := singles.insert i
    if rest.isEmpty then identified := identified+1
    best := min best rest.length
  unless (identified == 0) == (n ≤ 5) && (n > 6 || safe (List.range alternatives.length) n classes == (n ≤ 5)) do
    throw <| IO.userError "cover"
  IO.println s!"{n},{menus.length},{best},{identified},{singles.size}"

end DMinStudy

def main : IO Unit := do
  let b := Trial.center
  for v in Trial.alternatives do
    unless Box.history Trial.strategy b 6 != Box.history Trial.strategy v 6 do
      throw <| IO.userError "response"
  IO.println "probes,choices,min_survivors,identify_center,singleton_indices"
  for n in [:Trial.classes.length+1] do DMinStudy.test n
