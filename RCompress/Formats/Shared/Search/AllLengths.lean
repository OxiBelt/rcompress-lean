import RCompress.Formats.Shared.Search.ProbeTranspose

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

def bases := List.range' 4 28

theorem admissible {n : Nat} : n ∈ bases ↔ 4 ≤ n ∧ n ≤ 31 := by
  simp only [bases,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,a,rfl⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨n-4,by omega,by omega⟩

theorem single (d : Dictionary) (out : Bytes) (j : Job) (ns : List Nat)
    (unique : ns.Nodup) :
    (ns.map fun n => price fewer d out n j).sum ≤ j.rows.length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
    rw [List.map_cons,List.sum_cons]
    by_cases h : route j.shape out.length = .exact n
    · have stop : (ns.map fun k => price fewer d out k j) = ns.map (fun _ => 0) := by
        apply List.map_congr_left
        intro k mem
        exact idle (fun e => absent ((Request.exact.inj (h.symm.trans e)).symm ▸ mem))
      rw [stop,zeroColumn,Nat.add_zero]
      exact unitPrice ..
    · rw [idle h,Nat.zero_add]
      exact ih distinct

theorem across (d : Dictionary) (out : Bytes) {ns : List Nat} (unique : ns.Nodup) :
    total fewer d out ns ≤ d.transforms.size := by
  rw [byClass,← count d.transforms]
  generalize jobs d.transforms = js
  unfold rowCount
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (single d out j ns unique) ih

theorem allLengths {d : Dictionary} (good : wellFormed d) (out : Bytes) :
    total fewer d out bases ≤ 255 :=
  Nat.le_trans (across d out (List.nodup_range' ..)) good.2.2.1

end Length

end RCompress.Shared.Search
