import RCompress.Experiments.DirectoryInputs
import RCompress.Experiments.DirectoryCounter
import RCompress.Formats.Brotli.Builtin

open RCompress Container Container.Access
namespace CGuardStudy

def small (s : Brotli.Standard) (p : Policy) : IO Unit := do
  let mut cases := 0
  let mut refused := 0
  let mut noIndex := 0
  for (_,xs) in Examples.inputs p.profile do
    let some f := inspect p.profile xs | throw <| IO.userError "input"
    let n := declared f.entries
    let indexed := (listed f.entries).isSome
    for k in [0,n-1,n,n+1].eraseDups do
      let a := xs.toArray
      let expected := extract p s k xs
      unless expected.isSome == decide (n ≤ k) do throw <| IO.userError "threshold"
      for brief in [true,false] do
        let passes := allow p.profile brief k a
        let got := guarded p s brief k a
        unless got == expected && (passes == (!indexed || decide (n ≤ k))) do
          throw <| IO.userError "rule"
        if !passes then refused := refused+1
        if !indexed && k < n then noIndex := noIndex+1
        cases := cases+1
  IO.println s!"{cases} valid queries, {refused} refused early, {noIndex} insufficient without directory"

def mutations (s : Brotli.Standard) (brief : Bool) : IO Unit := do
  let mut cases := 0
  let mut yes := 0
  let mut early := 0
  let mut late := 0
  for bs in [Examples.early 4,Footer.Pairs.second,Store.complete {} [1,2,3,4],
      Builder.emit {} (Experiments.Box.annotated Examples.key)] do
    let p : Policy := { key := some Examples.key }
    let mut inputs := (List.range (bs.length+1)).map (fun i => bs.take i)
    for i in [:bs.length] do
      for j in [:8] do inputs := bs.modify i (· ^^^ (1 <<< UInt8.ofNat j))::inputs
    for xs in inputs do
      for limit in [0,55,56] do
        let direct := extract p s limit xs
        let a := xs.toArray
        unless guarded p s brief limit a == direct &&
            guarded {p with profile.paddingAfterFooter := true} s brief limit a ==
              extract {p with profile.paddingAfterFooter := true} s limit xs do
          throw <| IO.userError "mismatch"
        if direct.isSome then yes := yes+1
        else if allow p.profile brief limit a then late := late+1
        else early := early+1
        cases := cases+1
  IO.println s!"brief={brief}, {cases} queries, {yes} accepted, {early} early, {late} late"

end CGuardStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  for mode in [Convention.main,.ordering] do
    CGuardStudy.small s { key := some Access.Examples.key, profile.convention := mode }
  for brief in [false,true] do CGuardStudy.mutations s brief
