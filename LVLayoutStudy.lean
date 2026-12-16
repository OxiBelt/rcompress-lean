import RCompress.Formats.Brotli.Reference.TableExtent

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "lists,operations,shift,context,mapBytes,wordBytes,transformBytes,total"
  let words : Words := ⟨1 :: List.replicate 27 0,List.replicate 8 65⟩
  for k in [1,2,7,16,32,63,64] do
    for m in [1,2,128,254,255] do
      for shift in [false,true] do
        let op : Recipe := ⟨0,0,if shift then 22 else 0⟩
        let r : Recipes := ⟨[],List.replicate m op,if shift then List.replicate m 12 else []⟩
        for ctx in [false,true] do
          let b : Bindings := ⟨List.replicate k ⟨0,0⟩,if ctx then some (List.replicate 64 0) else none⟩
          let f : Shared.File := ⟨[],⟨[words],[r],b⟩⟩
          let t := f.tables
          unless Shared.File.read false f.put == some f &&
              bindingCost t == 2+2*k+(if ctx then 64 else 0) &&
              recipeCost t == 4+m*(if shift then 5 else 3) &&
              f.put.length == 5+wordCost t+recipeCost t+bindingCost t do
            throw <| IO.userError "size"
          IO.println s!"{k},{m},{shift},{ctx},{bindingCost t},{wordCost t},{recipeCost t},{f.put.length}"
