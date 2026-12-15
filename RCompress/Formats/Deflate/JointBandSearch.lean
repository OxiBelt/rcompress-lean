import RCompress.Formats.Deflate.JointCompact

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

/-- This is a coverage guard, not a performance calibration.
    Callers can also select one of the original policies. -/
def adaptive (r : Request) :=
  if high : 0 < r.width ∧ 2*r.width-2 ≤ r.work.cap then
    r.work.usingSelector coding (Compact.selector r high.1 high.2)
  else r.solutions .span

def compact (r : Request) := Project.prune stored (adaptive r)

variable {r : Request} {x : Flat.Entry} {p : Price}

theorem answer (wide : 0 < r.width) :
    Answer coding r.work.routes r.width r.work.cap (adaptive r) := by
  rw [adaptive]
  split
  · exact r.work.selected coding _ wide
  · exact Request.answer wide _

theorem unchanged (wide : 0 < r.width) (m : Method) :
    p ∈ (adaptive r).map Solution.price ↔ p ∈ (r.solutions m).map Solution.price :=
  (answer wide).exact.trans (Request.answer wide m).exact.symm

theorem global (wide : 0 < r.width) (deep : r.work.Full) :
    Answer coding (fun ts => Expands limits r.history ts r.source) r.width r.work.cap (adaptive r) :=
  (answer wide).change (fun _ room => Request.route deep room)

theorem wire (wide : 0 < r.width) (hit : x ∈ adaptive r) :
    Physical r (write x) x.tokens x.price.1 x.price.2 := by
  obtain ⟨route,code,price,prog,legal,exact⟩ := (answer wide).valid _ hit
  have spec := encoded (r.sound _ route)
  rw [price_iff.mp (show coding.Prices x.tokens x.price.1 from ⟨_,code,price⟩)] at spec
  exact ⟨spec,_,prog,_,legal,exact⟩

theorem byte_exact (wide : 0 < r.width) (deep : r.work.Full) :
    p ∈ (compact r).map stored ↔ Project.Minimal (BytePrice r) p := by
  apply Project.exact
  · intro y hit
    have physical := wire wide hit
    exact ⟨_,_,_,physical,physical.1.size.2⟩
  · intro q valid
    obtain ⟨z,hit,low⟩ := below wide deep .span q valid
    have mem := (unchanged (p := z.price) wide .span).mpr (List.mem_map.mpr ⟨_,hit,rfl⟩)
    obtain ⟨x,there,eq⟩ := List.mem_map.mp mem
    exact ⟨_,there,by unfold stored;rw [eq];exact low⟩

theorem realized_compact (wide : 0 < r.width) (hit : x ∈ compact r) :
    inflateFixed r.history r.source.length (write x) = some r.source ∧
    x.run r.width r.work.cap r.history = some r.source ∧
    (write x).length = (stored x).1 ∧ (x.tasks r.width r.work.cap).length = (stored x).2 := by
  have active : x ∈ adaptive r := ((Project.order stored).basic _).valid x hit
  have ok := (answer wide).valid _ active
  have physical := wire wide active
  have grammar := grammar.mpr ⟨_,_,physical.1⟩
  exact ⟨inflateFixed_iff.mpr ⟨Nat.le_refl _,grammar⟩,
    (ok.execute (r.sound _ ok.1)).1,physical.1.size.2,ok.2.2.2.2.2⟩

end RCompress.Deflate.JointFixed
