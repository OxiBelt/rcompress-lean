import RCompress.Formats.Gzip.GIndexModel

open RCompress Gzip Gzip.Subfields

namespace GIndexStudy

def directory (xs : List Descriptor) (d : Descriptor) := d::xs

def words : Nat → List Bytes
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs => [0::xs,1::xs,2::xs]

def oracle : IO Unit := do
  let mut total := 0
  let mut ok := 0
  let mut exact := 0
  for len in [:9] do
    for bs in words len do
      let a := ([0,3,4]++bs++[1,0]).toArray
      for n in [:len+4] do
        let observed := indexed a directory [] 3 n
        let direct := if n ≤ len+2 then parse ((bs++[1,0]).take n) else none
        let count := probes a 3 n
        unless observed == direct.map (fun xs => (xs.map project).reverse) &&
            count ≤ 4*(n/4) && count%4 == 0 do throw <| IO.userError "prefix"
        if let some xs := direct then
          unless count+mass xs == n do throw <| IO.userError "data"
          ok := ok+1
        if count == 4*(n/4) then exact := exact+1
        total := total+1
  unless indexed #[1] directory [] 1 0 == some [] &&
      (indexed #[1] directory [] 2 0).isNone &&
      (indexed (Array.replicate 65536 1) directory [] 0 65536).isNone do
    throw <| IO.userError "bounds"
  IO.println s!"{total} queries, {ok} accepted, {exact} reached rounded input bound"

def report (r n : Nat) : IO Unit := do
  let xs := if r == 0 then [] else exampleOf (r-1) (n-4*r)
  let data := bytes xs
  let a := ([77,88]++data++[65,112,0,0]).toArray
  let observed := indexed a (fun k d => (k.1+1,k.2+d.length)) (0,0) 2 n
  let bill := probes a 2 n
  unless data.length == n && parse data == some xs && observed == some (r,mass xs) &&
      bill == 4*r && bill+mass xs == n && attempts data == r do
    throw <| IO.userError "census"
  IO.println s!"{n},{r},{bill},{mass xs}"

end GIndexStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← GIndexStudy.oracle
  IO.println "length,items,probes,untouched"
  GIndexStudy.report 0 0
  for r in [1,2,8,32,128,512,2048,8192,16383] do
    for n in [4*r,4*r+3,65535].eraseDups do
      GIndexStudy.report r n
