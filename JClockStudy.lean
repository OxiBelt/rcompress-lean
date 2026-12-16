import RCompress.Algorithms.Waves.StampedRows

open RCompress.LZ.Wave.Local.Skip

def main : IO Unit := do
  IO.println "slots,updates,readable,live,stale,stores"
  for w in [0,1,2,3,4,8,13,64,65,128,258] do
    let mut q : Cache Nat := Cache.init w
    let mut source : Array (List Nat) := #[]
    let mut stale := 0
    let mut live := 0
    let mut all := 0
    let mut stores := 0
    for t in [:1033] do
      let v := if t%13 < 4 || t%7 == 1 then [t] else []
      source := source.push v
      q := q.put t v
      if !v.isEmpty && 0 < w then stores := stores+1
      unless q.rows.size == w && q.marks < 2^w do throw <| IO.userError "size"
      for d in [1:min w (t+1)+1] do
        let expected := source[t+1-d]?.getD []
        unless q.read (t+1) d == expected do throw <| IO.userError "time"
        if q.raw (t+1) d != expected then stale := stale+1
        if q.live d then live := live+1
        all := all+1
    IO.println s!"{w},1033,{all},{live},{stale},{stores}"
