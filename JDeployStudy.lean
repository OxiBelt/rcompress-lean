import RCompress.Formats.Deflate.Learned.LearnedPolicy

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let h := List.replicate 16 (0 : UInt8)
  let gap : Bytes := [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
  let books := [trained [],trained [.copy 1 3],trained [.copy 1 3,.copy 3 4,.copy 5 8],
    trained [.lit 0,.copy 1 3,.copy 2 6],Learned.dense]
  IO.println "case,book,groups,header,fee,width,peak,total,header_total,edges_total,checks"
  for (v,id) in [h,gap].zipIdx do
    for (b,k) in books.zipIdx do
      let r : Learned.Request := ⟨h,v,9,6,4,16⟩
      let g := guardTariff b r
      let a := r.work.restricted
      let fetch := Joint.fetch a.input.size (Joint.build g a 4 16 v.length)
      let rate := Quote.reader b .paired
      let mut groups : List (Probe.Input 6) := []
      for i in [h.length:a.input.size] do
        let es := a.edges i
        for j in [3:v.length+1] do
          let ts := es.filter (fun x => x.size == j)
          if eq : ts.length = 6 then
            let obs := Learned.Census.observe ts rate 16 i j fetch
            groups := (fun key => obs (key.map (Fin.cast eq.symm))) :: groups
      unless !groups.isEmpty do throw <| IO.userError "group"
      for (head,fee) in [(1,1),(4,1),(12,1),(3,4)] do
        let chosen := Learned.Census.policies groups head fee
        let plain := Probe.Oracle.score head fee (Probe.Tree.inspect 6) groups
        let other := Probe.Oracle.score head fee (Probe.Tree.priceFirst 6) groups
        unless [plain,other].all (fun x => chosen.any (fun z => decide (Under z.value x))) do
          throw <| IO.userError "coverage"
        for z in chosen do
          let mut checks := 0
          for i in [h.length:a.input.size] do
            let es := a.edges i
            for j in [3:v.length+1] do
              let ts := es.filter (fun x => x.size == j)
              if eq : ts.length = 6 then
                let t : Probe.Tree ts.length := eq.symm ▸ z.tree
                let out := Learned.Census.issue ts rate 4 16 i j fetch t
                let reference := ts.flatMap (Joint.proposals g 4 16 i fetch)
                unless out == reference do throw <| IO.userError "deploy"
                checks := checks+1
          IO.println s!"{id},{k},{groups.length},{head},{fee},{chosen.length},{z.value.1},{z.value.2},{plain.2},{other.2},{checks}"
