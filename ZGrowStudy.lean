import RCompress.Cost.GrowTotals

open RCompress PrefixCode Threshold

namespace ZGrowStudy

def check (B w : Nat) (reference : Cache.Cache) : IO Unit := do
  let built := Slice.direct B w 8
  unless built == Slice.make reference B w do throw <| IO.userError "row mismatch"
  let oracle := Slice.lookup built B
  let mut queries := 0
  let mut updates := 0
  for j in [:8] do
    let mut calls := 0
    let mut prev := 0
    let mut fields := 0
    let mut height := 0
    let mut nonempty := 0
    for i in [:built[j]!.size] do
      let x := i+2
      let row := built[j]![i]!
      if row.size > 0 then nonempty := nonempty+1
      for slot in [:row.size] do
        let b := Slice.lo B j x + slot
        let earlier := oracle j b (x-1)
        let (last,n) := Slice.charged oracle (j+1) (x-1) (b-(x-1)) (9-j)
        unless row[slot]!.toNat == earlier+last &&
            (n == 0 || b > x-1+Slice.capacity (x-1) (n-1)) &&
            (n == 9-j || b ≤ x-1+Slice.capacity (x-1) n) do
          throw <| IO.userError "accounting"
        fields := fields+1
        if x > 2 then prev := prev+1
        calls := calls+n
        height := max height n
    unless calls == Slice.rowCalls B j && calls == Slice.fastRow B j &&
        fields == Slice.countRow B j do throw <| IO.userError "bounds"
    updates := updates+fields
    queries := queries+calls
    IO.println s!"{B},{j},{nonempty},{fields},{prev},{calls},{height},{Slice.rowBound B j}"
  unless queries == Slice.totalCalls B && updates == Slice.cells built do
    throw <| IO.userError "totals"

end ZGrowStudy

def main : IO Unit := do
  IO.println "budget,level,nonempty,fields,previous,later,longest,bound"
  let oracle := Cache.build 10
  ZGrowStudy.check 254 36 oracle
  ZGrowStudy.check 127 32 oracle
