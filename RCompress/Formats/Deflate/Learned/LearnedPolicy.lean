import RCompress.Formats.Deflate.Learned.LearnedCensus
import RCompress.Algorithms.Waves.ProbeDepth

namespace RCompress.Deflate.Learned.Census
open LZ Wave Wave.Joint Probe.Normal

def policies {n : Nat} (samples : List (Probe.Input n)) (header fee : Nat) :=
  DP.dispatch header fee samples

variable {ts : List Token} {n i h a : Nat} {r : Request}
  {xs : List (Probe.Input ts.length)} {z : Probe.Oracle.Offer ts.length}

theorem grouped (b : Model) (k : Quote.Layout)
    (same : ∀ u ∈ ts, u.size = n) (subset : ts ⊆ r.work.restricted.edges i)
    (fetch : Lookup Unit Unit) (hit : z ∈ policies xs h a) :
    issue ts (Quote.reader b k) r.width r.work.cap i n fetch z.tree =
      ts.flatMap (proposals (guardTariff b r) r.width r.work.cap i fetch) := by
  have ok := ((DP.front h a xs).valid _ hit).1
  rw [ordered _ _ _ _ _ ok same,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  exact fun t seen => Quote.one b k r fetch (Quote.edge (subset seen))

theorem applicable (hit : z ∈ policies xs h a) :
    z.tree.Exact ∧ Probe.Oracle.Minimal h a xs z.value ∧
      ∀ x, (z.tree.path x).Nodup ∧ (z.tree.path x).length ≤ ts.length+1 :=
  ⟨((DP.front h a xs).valid _ hit).1,
    (DP.minimal h a xs z.value).mp (List.mem_map.mpr ⟨_,hit,rfl⟩),
    fun x => DP.bound _ _ _ hit x⟩

end RCompress.Deflate.Learned.Census
