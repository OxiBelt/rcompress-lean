import RCompress.Formats.Zstd.Joint.PrefixRelaxation
import RCompress.Formats.Zstd.Joint.ContextProfile

namespace RCompress.Zstd.Joined.Stored.Compact.Context.Method
open LZ Wave Joint

def engine (m : Method) (r : Request) (small : r.source.length ≤ 131072)
    (wide : 0 < r.width) :
    Relax (repriced r).tariff r.work.restricted r.width r.work.cap := by
  have len : r.source.length = r.work.restricted.input.size := by
    simp [Work.restricted,HistoryGraph.clip,Work.input,Graph.indexed,Request.work]
  rw [repriced,len]
  apply m.model _ (Pending.live r small) _ wide _
  intro j ts path
  exact Graph.legal_route (HistoryGraph.route.mp path).1

def solutions (m : Method) (r : Request) :=
  if h : 0 < r.width ∧ r.source.length ≤ 131072 then
    (m.engine r h.2 h.1).search (selector r)
      (min (span r.work.restricted) r.source.length) 0
  else []

def search (m : Method) (r : Request) := frontier (m.solutions r)

theorem unique (m n : Method) : m = n := by
  have eq : m.compute = n.compute := by
    funext u i x y
    exact Bool.eq_iff_iff.mpr ((m.sound u i x y).trans (n.sound u i x y).symm)
  cases m;cases n;cases eq;rfl

theorem identical (m n : Method) (r : Request) : m.search r = n.search r :=
  congrArg (fun x => search x r) (unique m n)

variable (m : Method) {r : Request} {p : Price}

theorem answer (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    Answer (program r).tariff r.work.routes r.width r.work.cap (m.solutions r) := by
  rw [solutions,dite_eq_left ⟨wide,small⟩]
  have room := Ring.defaultSlots r.work.restricted r.work.history.length
  rw [r.work.remaining] at room
  apply restore_answer r.work.sound
  apply ((m.engine r small wide).answer (selector r) wide room (Nat.zero_le _)).change
  intro ts enough
  exact HistoryGraph.route.trans (and_iff_left enough)

theorem exact (wide : 0 < r.width) (small : r.source.length ≤ 131072) (deep : r.work.Full) :
    p ∈ (m.search r).map view ↔ p ∈ Product.reference r :=
  (Stored.projection (Compact.accurate small) (global deep (m.answer wide small))).trans Product.exact.symm

theorem equivalent (wide : 0 < r.width) (small : r.source.length ≤ 131072) (s : Law) :
    p ∈ (m.search r).map view ↔ p ∈ (s.search r).map view :=
  (Law.rounding (m.answer wide small)).trans (Law.rounding (s.answer wide small)).symm

theorem delivered (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    {x : Solution Position Unit} (hit : x ∈ m.search r) :
    Expands Group.limits [] x.tokens r.source ∧
    (body x.tokens).length = (view x).1 ∧ x.run r.width r.work.cap [] = some r.source := by
  have ok := (m.answer wide small).valid x (Stored.selected hit)
  exact ⟨r.work.sound _ ok.1,(realized (Compact.accurate small) r.work.sound ok).2⟩

end RCompress.Zstd.Joined.Stored.Compact.Context.Method
