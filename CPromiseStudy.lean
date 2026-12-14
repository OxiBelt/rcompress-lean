import RCompress.Cost.FooterMinimum
import RCompress.Formats.Brotli.Builtin
import Std.Data.HashSet.Basic
open RCompress Container Container.Footer

namespace CPromiseStudy

def word (a b d n : Nat) : Bytes :=
  let foot := Pad.field d (1+a+b)++[10]++(Pad.field a n).reverse++(Pad.field b 0).reverse
  Pairs.front++List.replicate (28-foot.length) 0++foot

abbrev Case := Bytes × Nat × Nat

def examples : IO (Array Case) := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  let mut examples := #[]
  for a in [1:10] do
    for b in [1:10] do
      for d in [1:10] do
        for n in [0,37] do
          let xs := word a b d n
          let wanted := some (Footer.mk n 0,1+a+b+d)
          unless xs.length == 37 && locateEnd xs.toArray == wanted && inferEnd xs.toArray == wanted &&
              unpack {} s 0 xs == some [[]] do throw <| IO.userError "valid"
          examples := examples.push (xs,n,1+a+b+d)
  unless (locateEnd Pairs.invalid.toArray).isNone && (unpack {} s 0 Pairs.invalid).isNone &&
      inferEnd Pairs.invalid.toArray == some (Pairs.empty,28) do throw <| IO.userError "invalid"
  return examples

def visit (items : Array Case) (k : Nat) : Nat × Nat := Id.run do
  let mut observed : Std.HashSet Bytes := {}
  let mut answers : Std.HashSet Case := {}
  for (xs,n,len) in items do
    let key := xs.reverse.take k
    observed := observed.insert key
    answers := answers.insert (key,n,len)
  return (observed.size,answers.size-observed.size)

end CPromiseStudy

def main : IO Unit := do
  let items ← CPromiseStudy.examples
  let extra := items.push (Pairs.invalid,0,0)
  IO.println "suffix,valid_samples,extra_answers,all_samples,extra_with_invalid"
  for k in [:29] do
    let (n,v) := CPromiseStudy.visit items k
    let (m,w) := CPromiseStudy.visit extra k
    unless (v == 0) == decide (27 ≤ k) && (w == 0) == decide (28 ≤ k) do
      throw <| IO.userError "window"
    IO.println s!"{k},{n},{v},{m},{w}"
