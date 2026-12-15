import RCompress.Experiments.LineCases

open RCompress.Deflate.Describe.Line

namespace DZLineStudy

def brute (a : Row) : Option Nat := Id.run do
  let mut best := none
  for i in [:a.room+1] do
    for k in [:a.room/3+1] do
      let z : Pick := ⟨i,k⟩
      if Fits a z then
        let price := charge a z
        best := some (min (best.getD price) price)
  return best

def run (span : Nat) : IO Unit := do
  let mut checked := 0
  let mut impossible := 0
  let mut directOnly := 0
  let mut full := 0
  let mut up := 0
  let mut naive := 0
  for n in [:25] do
    for spare in [:8] do
      for d in [:8] do
        for r in [:15] do
          let a := Row.mk n (n+spare) span d r
          let z := formula a
          let exact := brute a
          let first := (pick a).map (charge a)
          let result := if Fits a z then some (charge a z) else none
          unless result == exact && first == exact do throw <| IO.userError "corner"
          checked := checked+1
          if exact.isNone then
            impossible := impossible+1
            continue
          if z.repeats == 0 then directOnly := directOnly+1
          else if z.repeats == whole a then full := full+1
          else up := up+1
          let greedy := narrow a (ceiling a)
          if !decide (Fits a greedy) || charge a z < charge a greedy then naive := naive+1
  IO.println s!"{span},{checked},{impossible},{directOnly},{full},{up},{naive}"

end DZLineStudy

def main : IO Unit := do
  IO.println "span,rows,impossible,no_repeat,quotient,round_up,ceiling_misses"
  for w in [3,4,5,6,10,138] do DZLineStudy.run w
