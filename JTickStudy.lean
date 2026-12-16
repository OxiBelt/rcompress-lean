import RCompress.Algorithms.Waves.SparseHistory

open RCompress.LZ.Wave.Local.Skip

def main : IO Unit := do
  IO.println "slots,pattern,time,live,blank_runs,checks"
  for w in [0,1,2,5,17,33,64,127,258] do
    for p in [0,1,4,23,258] do
      let mut expected : Array (List Nat) := #[]
      let mut q : Cache Nat := Cache.init w
      let mut count := 0
      let mut live := 0
      let mut runs := 0
      for x in [:64] do
        if x%4 == 2 then
          let k := if x%8 == 2 then p else p/2
          q := q.blank k
          expected := expected ++ Array.replicate k []
          runs := runs+1
        else
          let v := if x%7 = 0 then [] else [x]
          q := q.put expected.size v
          expected := expected.push v
        let n := expected.size
        for d in [1:min n w+1] do
          let actual := q.read n d
          unless actual == expected[n-d]?.getD [] do throw <| IO.userError "fetch"
          if !actual.isEmpty then live := live+1
          count := count+1
      IO.println s!"{w},{p},{expected.size},{live},{runs},{count}"
