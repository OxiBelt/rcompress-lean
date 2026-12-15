import RCompress.Cost.QuoteArithmetic

open RCompress Deflate Deflate.Describe

namespace DZSolveStudy

def cheaper : Option Nat → Option Nat → Option Nat
  | none,y => y
  | x,none => x
  | some x,some y => some (min x y)

def option (a : Array (Option Nat)) (n lo hi price extra : Nat) : Option Nat := Id.run do
  if price == 0 then return none
  let mut answer := none
  for k in [lo:min n hi+1] do
    answer := cheaper answer (a[n-k]?.join.map (· + price + extra))
  return answer

def run (positive : Bool) (l : Nat) (values : List Nat) : IO Unit := do
  let w := if positive then 8 else 0
  let mut profiles := 0
  let mut problems := 0
  let mut valid := 0
  let mut visits := 0
  let mut single := 0
  let mut seven := 0
  let mut fast := 0
  for d in values do
    for r in values do
      for s in (if positive then [0] else values) do
        let p := fun i : Nat => if i == w then d else if i == 16 then r else if i == 17 then s
          else if i == 18 then l else 0
        profiles := profiles+1
        let mut tab : Array (Option Nat) := #[]
        for n in [:319] do
          let cold := if n == 0 then some 0 else cheaper (option tab n 1 1 d 0)
            (cheaper (option tab n 3 10 s 3) (option tab n 11 138 l 7))
          let warm := cheaper cold (option tab n 3 6 r 2)
          tab := tab.push warm
          for seed in [false,true] do
            let expected := if seed then warm else cold
            let menu := Number.menu p w seed n
            let best := (menu.minOn? (Number.bill p w)).map (Number.bill p w)
            unless best == expected && menu.length ≤ 7 && (!positive || menu.length ≤ 1) do
              throw <| IO.userError s!"mismatch {positive} {d} {r} {s} {l} {seed} {n}"
            problems := problems+1
            visits := visits+menu.length
            if expected.isSome then valid := valid+1
            if menu.length == 1 then single := single+1
            if menu.length == 7 then seven := seven+1
            if decide (Number.Range p w n) && decide (Number.skip p n) then fast := fast+1
  IO.println s!"{w},{l},{profiles},{problems},{valid},{visits},{single},{seven},{fast}"
  (← IO.getStdout).flush

def commands (seed : Bool) (n : Nat) : IO Unit := do
  let p := prices Number.upperExample
  let some new := Number.quote p 0 seed n | throw <| IO.userError "arithmetic"
  let some old := piece p (Number.prior 0 seed) 0 n | throw <| IO.userError "DP"
  let bits := render Number.upperExample.alphabet new.commands
  let suffix := Wire.low 7 88
  unless old.price == new.price && bits.length == new.price &&
      Dynamic.readWidths Number.upperExample.alphabet (Number.prior 0 seed) n (bits++suffix) ==
        some (List.replicate n 0,suffix) do
    throw <| IO.userError "emission"

end DZSolveStudy

def main (args : List String) : IO Unit := do
  let values := if args.contains "--quick" then [0,1,4,7] else List.range 8
  IO.println "width,price18,profiles,problems,feasible,examined,single,seven,immediate"
  DZSolveStudy.run true 0 values
  for l in [:8] do DZSolveStudy.run false l values
  for n in [0,1,2,3,4,6,10,11,17,30,31,32,138,139,148,278,318] do
    for seed in [false,true] do DZSolveStudy.commands seed n
