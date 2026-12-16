import RCompress.Formats.Deflate.Learned.LearnedProduct

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

/-- Enumerate all source parses accepted by the alphabet, then every physical
    program and every direct schedule. The prices use the actual encoder bits. -/
def paths (b : Model) (r : Request) :=
  (LZ.enumerate limits r.history r.source).filter (fun ts => ts.all b.enabled)

def product (b : Model) (r : Request) :=
  (paths b r).flatMap fun ts =>
    let bits := (b.encode true ts).length
    (Rebase.routes r.work.cap ts [Direct.mode r.width]).map (fun us => (bits,us.length))

def oracle (b : Model) (r : Request) := Joint.Oracle.pareto (product b r)

variable {b : Model} {r : Request} {ts : List Token} {q : Price}

theorem path : ts ∈ paths b r ↔ Expands limits r.history ts r.source ∧ b.Supported ts := by
  rw [paths,List.mem_filter,LZ.mem_enumerate,List.all_eq_true]
  exact and_congr_right (fun h => b.supported_iff h)

theorem product_iff : q ∈ product b r ↔ BitPrice b r r.work.domain q := by
  rw [product,List.mem_flatMap]
  constructor
  · rintro ⟨tokens,member,others⟩
    obtain ⟨valid,enabled⟩ := path.mp member
    obtain ⟨us,live,rfl⟩ := List.mem_map.mp others
    obtain ⟨ops,ok,steps⟩ := Rebase.routes_iff.mp live
    exact ⟨b.raw tokens,tokens,valid,emit valid enabled,ops,ok,us,steps,rfl⟩
  · rintro ⟨bytes,tokens,_,legal,ops,ok,us,steps,count⟩
    exact ⟨tokens,path.mpr legal.legal,List.mem_map.mpr ⟨us,Rebase.routes_iff.mpr ⟨ops,ok,steps⟩,
      Prod.ext legal.size.1.symm count⟩⟩

theorem reference :
    q ∈ oracle b r ↔ Project.Minimal (BitPrice b r r.work.domain) q := by
  simp only [oracle,Joint.Oracle.undominated,product_iff,Project.Minimal]

theorem checked (wide : 0 < r.width) (deep : r.work.Full)
    (layout : Quote.Layout) (m : Wave.Local.Skip.Mode) :
    q ∈ (Reach.schedule b layout m r).map Solution.price ↔ q ∈ oracle b r :=
  (global wide deep layout m).trans reference.symm

end RCompress.Deflate.Learned
