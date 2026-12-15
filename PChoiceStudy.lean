import RCompress.Formats.Container.PaddingLengths

open RCompress RCompress.Container Container.Pad

def check (n cap : Nat) : IO (Nat × Nat × Nat) := do
  let oracle := (List.range' 1 9).filter fun k => k ≤ n && n-k ≤ cap && n-k < 128^k
  let got := Budget.options n cap
  unless got == oracle && Budget.choose n cap == oracle.head? do
    throw <| IO.userError "choice"
  for k in got do
    let bytes := Pad.field k (n-k)
    unless Wire.Varint.read 9 (bytes++[9,7]) == some (n-k,k,[9,7]) do
      throw <| IO.userError "header"
  let cost := got.headD 0
  return (got.length,if got.isEmpty then 1 else 0,cost-Pad.widthFor n)

def report (group : String) (amounts limits : List Nat) : IO Unit := do
  let mut candidates := 0
  let mut excluded := 0
  let mut shifted := 0
  let mut peak := 0
  for n in amounts do
    for cap in limits do
      let (k,no,extra) ← check n cap
      candidates := candidates+k
      excluded := excluded+no
      if extra > 0 then shifted := shifted+1
      peak := max peak extra
  IO.println s!"{group},{amounts.length*limits.length},{candidates},{excluded},{shifted},{peak}"

def main : IO Unit := do
  IO.println "group,pairs,choices,rejected,wider_than_default,largest_increase"
  report "small" (List.range 321) (List.range 322)
  for j in [1:10] do
    let r := 128^j
    report s!"radix-{j}" (List.range' (r-12) 25) (List.range' (r-16) 33)
