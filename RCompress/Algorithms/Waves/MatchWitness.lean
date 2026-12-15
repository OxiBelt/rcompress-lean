import RCompress.Algorithms.Waves.FilteredTable
import RCompress.Formats.Deflate.Shortest

namespace RCompress.LZ.Wave.Joint.Standalone
open RCompress.Deflate
def price (w cap : Nat) (ts : List Token) :=
  (Bellman.sum fixedPrice ts+10, Direct.Period.cost w cap ts)
def all (h v : Bytes) (w cap : Nat) :=
  Oracle.pareto ((LZ.enumerate {limits with window := cap} h v).map (price w cap))
def few (h v : Bytes) (w cap : Nat) :=
  Oracle.pareto ((LZ.paths (reduced {limits with window := cap} w) h v v.length).map (price w cap))
def bytes : Bytes := [0,1,0,1,0,0,1,0]

def saved : List Token := [.lit 0,.lit 1,.lit 0,.lit 1,.lit 0,.copy 5 3]

def near : List Token := [.lit 0,.lit 1,.lit 0,.lit 1,.lit 0,.copy 3 3]

theorem tie : distances limits [0,1,0,1,0] [0,1,0] 3 = [3,5] ∧
    waves 4 3 3 = waves 4 3 5 ∧ thin 4 3 [3,5] = [3] := by decide +kernel

theorem prices :
    decode limits [] saved = some bytes ∧ decode limits [] near = some bytes ∧
    price 4 32768 saved = (63,2) ∧ price 4 32768 near = (62,3) := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem witness : all [] bytes 4 32768 = [(63,2),(50,3)] ∧
    few [] bytes 4 32768 = [(74,2),(50,3)] := by decide +kernel

end RCompress.LZ.Wave.Joint.Standalone

namespace RCompress.LZ.Wave.Joint.Flat

variable {p : Limits} {h v : Bytes} {paths : List (List Token)} {domain : Domain}
    {w cap : Nat} {x : Price}

theorem computed (wide : 0 < w) (sound : Sound domain p h v)
    (admitted : ∀ ts, domain ts → Rebase.required ts ≤ cap)
    (all : ∀ ts, ts ∈ paths ↔ domain ts) (f : Bellman.Price) (extra : Nat) :
    x ∈ Oracle.pareto (paths.map (pair f extra w cap)) ↔
      Efficient (tariff f extra) domain w cap x := by
  have exact (z : Price) (mem : z ∈ paths.map (pair f extra w cap)) :
      Attained (tariff f extra) domain w cap z := by
    obtain ⟨ts,hit,rfl⟩ := List.mem_map.mp mem
    have valid := (all _).mp hit
    exact achievable sound wide valid (admitted _ valid)
  have lower (z : Price) (att : Attained (tariff f extra) domain w cap z) :
      ∃ y ∈ paths.map (pair f extra w cap), Under y z := by
    obtain ⟨ts,valid,charge,ops,prog,plan,legal,eq⟩ := att
    exact ⟨_,List.mem_map.mpr ⟨ts,(all _).mpr valid,rfl⟩,Nat.le_of_eq (price.mp charge),
      Nat.le_trans (Direct.Period.cheapest (sound _ valid) wide prog legal) (Nat.le_of_eq eq)⟩
  rw [Oracle.undominated]
  constructor
  · rintro ⟨mem,best⟩
    refine ⟨exact _ mem,?_⟩
    intro y yes low
    obtain ⟨z,seen,le⟩ := lower y yes
    have eq := best z seen (le.trans low)
    subst z
    exact low.eq le
  · rintro ⟨att,best⟩
    obtain ⟨z,mem,le⟩ := lower _ att
    have eq := best z (exact _ mem) le
    exact ⟨eq ▸ mem,fun y hit => best _ (exact y hit)⟩

end RCompress.LZ.Wave.Joint.Flat

namespace RCompress.LZ.Wave.Joint.Standalone
open RCompress.Deflate

theorem full :
    Efficient (Flat.tariff fixedPrice 10) (fun ts => Expands limits [] ts bytes) 4 32768 (63,2) := by
  have proof := (Flat.computed (p := limits) (h := []) (v := bytes)
    (domain := fun ts => Expands limits [] ts bytes) (w := 4) (cap := 32768)
    (by decide) (fun _ h => h) (fun _ valid => Rebase.window valid)
    (paths := LZ.enumerate limits [] bytes) (fun _ => LZ.mem_enumerate)
    (x := (63,2)) fixedPrice 10).mp
  apply proof
  change (63,2) ∈ all [] bytes 4 32768
  rw [witness.1];simp

theorem wire : inflate 8 (Packed.block 64 saved) = some bytes ∧
    (Packed.block 64 saved).length = 8 := by
  have valid := decode_iff.mp prices.1
  refine ⟨Packed.roundtrip valid (by decide),?_⟩
  rw [Packed.equal _ (fixed_ready valid),serialized_size,Shortest.total]
  have size : Bellman.sum fixedPrice saved+10 = 63 := congrArg Prod.fst prices.2.2.1
  rw [size]

end RCompress.LZ.Wave.Joint.Standalone
