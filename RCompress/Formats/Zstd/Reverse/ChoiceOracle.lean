import RCompress.Formats.Zstd.Reverse.ChoiceSize
import RCompress.Formats.Zstd.Reverse.DemandAlphabet

namespace RCompress.Zstd.Backward.Search.Product
open LZ Wave Wave.Joint

def plans (r : Query) (ts : List Token) :=
  let decodings := Rebase.routes r.task.work.cap ts [Direct.mode r.task.width]
  (Zstd.assignments r.start (asks 0 ts)).flatMap fun z =>
    let charge := (Search.serialize ts z.1).length
    decodings.map fun tasks => (charge,tasks.length)

def raw (r : Query) :=
  (LZ.enumerate Group.limits [] r.task.source).flatMap (plans r)

def reference (r : Query) := Joint.Oracle.pareto (raw r)

variable {r : Query} {p : Price}

theorem membership :
    p ∈ raw r ↔ Physical r r.task.work.domain p := by
  rw [raw,List.mem_flatMap]
  constructor
  · rintro ⟨ts,hit,seen⟩
    rw [plans] at seen
    obtain ⟨⟨vs,t⟩,ok,sub⟩ := List.mem_flatMap.mp seen
    obtain ⟨us,inside,rfl⟩ := List.mem_map.mp sub
    obtain ⟨ops,valid,run⟩ := Rebase.routes_iff.mp inside
    exact ⟨_,LZ.mem_enumerate.mp hit,_,_,assignments_iff.mp ok,rfl,_,valid,_,run,rfl⟩
  · rintro ⟨ts,legal,vs,t,assigned,sized,ys,valid,tasks,plan,used⟩
    exact ⟨ts,LZ.mem_enumerate.mpr legal,List.mem_flatMap.mpr
      ⟨(vs,t),assignments_iff.mpr assigned,List.mem_map.mpr
        ⟨tasks,Rebase.routes_iff.mpr ⟨_,valid,plan⟩,Prod.ext sized used⟩⟩⟩

theorem exact : p ∈ reference r ↔ Project.Minimal (Physical r r.task.work.domain) p := by
  simp only [reference,Joint.Oracle.undominated,membership,Project.Minimal]

theorem size (r : Query) (ts : List Token) :
    (plans r ts).length =
      (assignments r.start (asks 0 ts)).length *
        (Rebase.routes r.task.work.cap ts [Direct.mode r.task.width]).length := by
  apply Backward.Alphabet.cardinal
  intro a _;rw [List.length_map]

end RCompress.Zstd.Backward.Search.Product
