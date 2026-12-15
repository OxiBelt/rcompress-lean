import RCompress.Formats.Container.DirectoryKeys

open RCompress RCompress.Container RCompress.Container.Stream

namespace QMatchStudy

def entries (n : Nat) :=
  (List.range n).map fun i => Entry.mk (5+i*127) (List.replicate (3+(i*37)%53) (UInt8.ofNat i))

def trial (n : Nat) : IO Unit := do
  let data := entries n
  let bytes := fun x : Entry => x.head.length
  let mut good := 0
  let mut bad := 0
  let mut checks := 0
  let mut worst := 0
  let mut low := Debt.bytes data
  for k in [:n+1] do
    let early := data.take k
    let late := data.drop k
    let q := Debt.prior early.reverse
    let cost := Match.peak bytes (Match.start early) data
    unless cost == max (Debt.bytes early) (Debt.bytes late) do
      throw <| IO.userError "peak"
    worst := max worst cost
    low := min low cost
    let flipped := data.modify (k-1) (fun e => {e with ptr := e.ptr+1})
    for rows in [data,early,early.dropLast,flipped,data++data,data.reverse] do
      let directory := Directory.mk 0 rows
      let actual := Match.announce q 127 directory
      let ref := Match.alive (q.announce 127 directory)
      unless actual == ref && Match.peak bytes (Match.start early) rows ≤
          max (Debt.bytes early) (Debt.bytes rows) do throw <| IO.userError "price"
      if actual.isSome then good := good+1 else bad := bad+1
      for j in [0,k/2,k,n] do
        let soFar := rows.take j
        let h := min soFar.length early.length
        let same := soFar.take h == early.take h
        unless (soFar.foldlM Match.push (Match.start early)).isSome == same do
          throw <| IO.userError "overlap"
        checks := checks+1
  IO.println s!"{n},{n+1},{good},{bad},{checks},{low},{worst}"

end QMatchStudy

def main : IO Unit := do
  IO.println "rows,positions,successful,failed,partial_checks,min_retained,max_retained"
  for n in [0,1,2,4,8,16,32,64,128] do QMatchStudy.trial n
