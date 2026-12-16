

import RCompress.Algorithms.DynamicPaths
import RCompress.Prefix.DualAlphabet

namespace RCompress.Deflate.Learned
open LZ RCompress.Wire PrefixCode RCompress.Deflate.Dynamic

def width (b : Books) (i : Nat) := PrefixCode.width b.distances i
def extra (i : Nat) := i/2-1
def charge (b : Books) (i : Nat) := width b i + extra i
def Active (b : Books) (i : Nat) := i < 30 ∧ 0 < width b i

instance (b : Books) (i : Nat) : Decidable (Active b i) := by unfold Active;infer_instance

def symbol (d : Nat) := Band.find d offsets

theorem extras : offsets.zipIdx.all (fun z => decide (z.1.width = extra z.2)) := by
  decide +kernel

theorem table {d : Nat} (pos : 0 < d) (room : d ≤ 32768) :
    (Band.selected offsets d).width = extra (symbol d) := by
  obtain ⟨b,h,_⟩ := Band.locate distances_valid pos (by omega)
  have key : (b,symbol d) ∈ offsets.zipIdx := List.mem_zipIdx_iff_getElem?.mpr h
  rw [Band.selected_at h]
  exact of_decide_eq_true (List.all_eq_true.mp extras _ key)

variable {b : Books} {d i : Nat}

theorem bounds (ok : Active b i) : 1 ≤ charge b i ∧ charge b i ≤ 28 := by
  have valid := (width_spec ok.2).depth_le b.right
  change width b i ≤ 15 at valid
  have hi := ok.1
  have lo := ok.2
  unfold charge extra
  omega

theorem raw (ok : Active b (symbol d)) (pos : 0 < d) (room : d ≤ 32768) (z : Nat) :
    Reprice.offsetFee b.distances.toArray z d = charge b (symbol d) := by
  change Reprice.code _ _ (symbol d) + (Band.selected offsets d).width = _
  rw [Reprice.active ok.2,table pos room]
  rfl

theorem fee (ok : Active b (symbol d)) (pos : 0 < d) (room : d ≤ 32768) (z : Nat) :
    Reprice.fromDistance b.distances.toArray z d = charge b (symbol d) := by
  rw [Reprice.fromDistance,Arithmetic.distance_eq pos room]
  exact raw ok pos room z

end RCompress.Deflate.Learned
