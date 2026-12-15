import RCompress.Formats.Container.VarintTerminal

open RCompress Wire Varint Varint.Stream
namespace JFieldStudy

def samples (k : Nat) : List Nat :=
  let size := 128^k
  if k ≤ 2 then List.range size else
    [0,1,127,128,129,16383,16384,size/128-1,size/128,size/2-1,size/2,size-2,size-1] ++
      (List.range 8192).map (fun i => ((i+103)*(i+137)*982451653131071)%size)

def run (k : Nat) : IO Unit := do
  let points := samples k
  let mut long := 0
  let mut total := 0
  for n in points do
    let bs := Terminal.expand k n
    let word := Terminal.encode k n
    let some (x,len,tail) := field.run (bs ++ [128,7,9]) | throw <| IO.userError "refused"
    unless x == n && len == k && tail == [128,7,9] && Terminal.width word == k &&
        Terminal.read word == (n,bs) && (Terminal.magnitude word).toNat == n &&
        Terminal.closeWord (Word.save bs.dropLast) (bs.getLastD 0) == word do
      throw <| IO.userError s!"transfer {k} {n}"
    if bs != put n then long := long+1
    total := total+word.toNat
  let first := (Terminal.encode k 0).toNat
  let last := (Terminal.encode k (128^k-1)).toNat
  IO.println s!"{k},{128^k},{first},{last},{points.length},{long},{total}"

end JFieldStudy

def main : IO Unit := do
  IO.println "width,count,first_code,last_code,checked,nonminimal,sum"
  for k in [1:10] do JFieldStudy.run k
