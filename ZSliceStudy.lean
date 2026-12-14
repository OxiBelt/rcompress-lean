import RCompress.Cost.SliceSize

open RCompress PrefixCode Threshold
namespace ZSliceStudy

def run (cache : Cache.Cache) (w B limit : Nat) : IO Unit := do
  let t := Slice.make cache B w
  let f := Slice.lookup t B
  let mut signatureTests := 0
  for j in [:2008] do
    let k := if j < 4 then j else if j < 8 then limit-1-(j-4) else (j-7)*limit/2001
    let path := Slice.extract f 0 1 B k 10
    unless Cache.extract cache 10 1 B k == path && Slice.save f 0 B path == k &&
        Slice.load f B limit k == Cache.load cache B limit k do
      throw <| IO.userError "key"
    signatureTests := signatureTests+1
  if signatureTests != 2008 || (Slice.load f B limit limit).isSome then
    throw <| IO.userError "domain"
  let mut total := 0
  let mut directory := 0
  for j in [:10] do
    let mut live := 0
    let mut queries := 0
    let mut maxValue := 0
    let mut maxX := 0
    let mut needed := 0
    for x in [2:min B (2^(j+1))+1] do
      let lo := Slice.lo B j x
      let hi := Slice.hi B j x
      if lo > hi then continue
      live := live+1
      maxX := max maxX x
      let mut big := 0
      for b in [lo:hi+1] do
        let price := f j b x
        unless price == Cache.before cache (9-j) b x do throw <| IO.userError "cell"
        maxValue := max maxValue price
        big := max big price
        queries := queries+1
      needed := needed+(hi-lo+1)*(big.log2+1)
    let stored := if j < 8 then t[j]!.foldl (fun n band => n+band.size) 0 else 0
    let count := if j < 8 then t[j]!.size else 0
    if j < 8 && stored != queries then throw <| IO.userError "layout"
    total := total+stored
    directory := directory+count
    IO.println s!"{B},{j},{live},{maxX},{queries},{maxValue},{stored},{count},{stored*w},{if j < 8 then needed else 0}"
  unless total == Slice.cells t && directory == 374 do throw <| IO.userError "storage"

end ZSliceStudy

def main : IO Unit := do
  let cache := Cache.build 10
  IO.println "budget,level,bands,max_x,queries,max_value,stored,entries,bits,variable_bits"
  ZSliceStudy.run cache 36 254 Enumerate.classes
  ZSliceStudy.run cache 32 127 3105072736
