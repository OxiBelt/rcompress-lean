import RCompress.Cost.GuardEffect
import RCompress.Experiments.DirectoryInputs
import RCompress.Formats.Brotli.Builtin

open RCompress Container
namespace CCutStudy
open Access

def compare (p : Policy) (s : Brotli.Standard) (xs : Bytes) (k : Nat) : IO Nat := do
  let a := xs.toArray
  let expected := extract p s k xs
  let mut refused := 0
  for brief in [false,true] do
    let gate := allow p.profile brief k a
    for w in [0,18,31,617,1024] do
      unless Access.filter p.profile brief w k a == gate &&
          guardedAt p s brief w k a == expected do throw <| IO.userError "outcome"
      if !gate then refused := refused+1
  return refused

def cases (s : Brotli.Standard) : IO Unit := do
  let mut checks := 0
  let mut refused := 0
  for xs in [Examples.early 4,Examples.copiedWrong 4,Footer.Pairs.invalid,
      Store.complete {} [42],Frame.put 4 [Store.piece [],.footer ⟨0,0⟩]] do
    let mut changes := (List.range (xs.length+1)).map (fun n => xs.take n)
    for i in [:xs.length] do
      for j in [:8] do changes := xs.modify i (· ^^^ (1 <<< UInt8.ofNat j))::changes
    for data in changes do
      for k in [0,1,42] do
        refused := refused+(← compare {} s data k)
        checks := checks+10
  for p in [Profile.mk .main true,Profile.mk .ordering false,Profile.mk .main false] do
    let input := Builder.emit p (Experiments.Box.annotated Examples.key)
    for k in [0,55,56,57] do
      refused := refused+(← compare {profile := p, key := some Examples.key} s input k)
      checks := checks+10
  IO.println s!"{checks} comparisons, {refused} early refusals"

def position (s : Brotli.Standard) (n i : Nat) : IO Unit := do
  let empty := Store.piece []
  let parts := List.replicate i empty++[Store.piece (List.replicate 8192 43)]++
    List.replicate (n-1-i) empty
  let file := (Builder.emit {} parts).toArray
  let some f := Footer.locateEnd file | throw <| IO.userError "footer"
  let some extent := request file f.1.directory | throw <| IO.userError "directory"
  for k in [8191,8192] do
    let expected := k == 8192
    let got := guardedAt {} s false 18 k file
    let trials := attemptsAt 18 k file f.1.directory
    unless got.isSome == expected && Access.filter {} false 18 k file == expected &&
        got == extract {} s k file.toList && trials == (if expected then n else i+1) do
      throw <| IO.userError "stop"
    IO.println s!"{n},{i},{k},{file.size},{extent},{trials}"

end CCutStudy

def main (args : List String) : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  if args == ["--oracle"] then return ← CCutStudy.cases s
  IO.println "resources,position,credit,file,directory,visited"
  for n in [1,4,16,64,256,1024] do
    for i in [0,n/2,n-1].eraseDups do CCutStudy.position s n i
