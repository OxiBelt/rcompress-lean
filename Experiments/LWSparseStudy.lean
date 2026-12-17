import RCompress.Formats.Shared.Search.SparseRanks

namespace Experiments.LWSparseStudy

open RCompress Brotli Shared Shared.Search

structure Cell where
  id : Nat
  deriving BEq, ReflBEq, LawfulBEq
instance : Hashable Cell := ⟨fun _ => 0⟩

def run : IO Unit := do
  IO.println "rows,modulus,occupied,queries,duplicates,constantHash"
  for n in [0,1,2,7,32,127,255,1024] do
    for m in [1,7,64,128,255] do
      let entries := (List.range n).map fun i => (i%m,(i*i+3*i+7)%263)
      let direct := Directory.build entries
      let colliding := Directory.build (entries.reverse.map fun (a,r) => (Cell.mk a,r))
      for q in [:256] do
        let naive := (entries.filterMap fun (a,r) => if a == q then some r else none).min?
        unless direct[q]? == naive && colliding[Cell.mk q]? == naive do
          throw <| IO.userError "rank"
      unless direct.size == min n m && colliding.size == direct.size do
        throw <| IO.userError "size"
      IO.println s!"{n},{m},{direct.size},256,{n-direct.size},true"

end Experiments.LWSparseStudy
