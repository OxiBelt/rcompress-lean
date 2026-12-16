import RCompress.Formats.Zstd.Reverse.MergePrepend

open RCompress Zstd Zstd.Quotient Backward.Fuse

def main : IO Unit := do
  IO.println "preceding,copies,commands,new_count,bits_saved,field_saving,byte_bound,actual"
  for p in [0,1,2,4,16,119,124,125,126,127,128,32509,32510,32511] do
    for k in [2,9] do
      let pre := List.replicate p (Sequence.mk 0 1 4)
      let before := pre ++ (Sequence.mk 1 1 34 :: List.replicate (k-1) ⟨0,1,34⟩)
      let after := pre ++ [Sequence.mk 1 1 (34*k)]
      let a := tally before
      let b := tally after
      let d := a.count-b.count
      let field := amount a.count - amount b.count
      let low := d+d/8+field
      let actual := sectionSize a-sectionSize b
      unless d == k-1 && b.bits+9*d ≤ a.bits && low ≤ actual do
        throw <| IO.userError "prefix"
      IO.println s!"{p},{k},{a.count},{b.count},{a.bits-b.bits},{field},{low},{actual}"
