import RCompress.Formats.Container.DirectoryFill

open RCompress RCompress.Container RCompress.Container.Stream.Pressure.Fill

namespace KFillStudy

def lengths (n : Nat) : Bool :=
  let d := value n
  let b := data n
  b.length+1 == n && Directory.parse b == some d && d.entries.length == later n+1 &&
    d.entries.all (fun e => e.head == head) &&
    (List.range (later n+1)).all fun m => m == 0 || 10+22*m < n

def run (n : Nat) (test : Bool) : IO Unit := do
  let m := later n
  let size := 1+zeroWidth n+(ptrWidth n+lenWidth n+4+22*m)
  unless size == n && 9+4*m < 2^63 && (m == 0 || 10+22*m < n) do
    throw <| IO.userError "range"
  if test && !lengths n then throw <| IO.userError "materialization"
  IO.println s!"{n},{m+1},{ptrWidth n},{lenWidth n},{zeroWidth n},{9+4*m},{test}"

end KFillStudy

def main : IO Unit := do
  IO.println "extent,rows,pointer_width,copy_len_width,repeated_width,next,materialized"
  for n in [8:513] do KFillStudy.run n true
  for n in [1023,1024,4096,16383,16384,16385] do KFillStudy.run n true
  for k in [3:10] do
    for n in [128^k-2,128^k-1,128^k] do
      if n < 2^63 then KFillStudy.run n false
