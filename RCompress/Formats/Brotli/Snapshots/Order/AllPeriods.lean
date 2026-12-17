import RCompress.Formats.Brotli.Snapshots.Order.UnalignedMenu
import RCompress.Formats.Brotli.Snapshots.Order.CompleteRows

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

open Palette

def periods (len : Nat) := (List.range ((len-1)/8)).map (· + 1)
def powers := (List.range 12).map (fun d => 2^d)

theorem included {u len : Nat} : u ∈ periods len ↔ 0 < u ∧ 8*u < len := by
  simp only [periods,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,h,rfl⟩;omega
  · intro h;exact ⟨u-1,by omega,by omega⟩

theorem boundedPeriods {len : Nat} (bound : len ≤ 32768) :
    (periods len).length ≤ 4095 := by
  rw [periods,List.length_map,List.length_range];omega

theorem includedPower {u : Nat} (dyadic : Dyadic u) : u ∈ 0::powers ∨ 32768 ≤ 8*u := by
  rcases dyadic with rfl|⟨d,rfl⟩
  · exact .inl List.mem_cons_self
  by_cases small : d < 12
  · exact .inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,List.mem_range.mpr small,rfl⟩))
  · have high := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt small)
    exact .inr (by omega)

variable {base vs other : List UInt64}

theorem compete (v : Policy) (ok : Represents base vs) (small : base.length ≤ 16)
    (len : vs.length ≤ 32768) {u : Nat} {us : List Nat}
    (allow : u ∈ 0::us ∨ vs.length ≤ 8*u) (legal : Represents other vs) :
    (choose v us base vs).2.bytes ≤ (Page.Ends.table u other vs).bytes := by
  rcases allow with hit|outside
  · exact global v ok small len hit legal
  · exact Nat.le_trans (global v ok small len List.mem_cons_self legal) (unpaged outside)

theorem every (v : Policy) (ok : Represents base vs) (small : base.length ≤ 16)
    (len : vs.length ≤ 32768) (u : Nat) (legal : Represents other vs) :
    (choose v (periods vs.length) base vs).2.bytes ≤ (Page.Ends.table u other vs).bytes := by
  apply compete v ok small len _ legal
  by_cases zero : u = 0
  · subst u;exact .inl List.mem_cons_self
  rcases Nat.lt_or_ge (8*u) vs.length with tight|broad
  · exact .inl (List.mem_cons_of_mem _ (included.mpr ⟨by omega,tight⟩))
  · exact .inr broad

theorem dyadic (v : Policy) (ok : Represents base vs) (small : base.length ≤ 16)
    (len : vs.length ≤ 32768) {u : Nat} (power : Dyadic u) (legal : Represents other vs) :
    (choose v powers base vs).2.bytes ≤ (Page.Ends.table u other vs).bytes :=
  compete v ok small len ((includedPower power).imp_right (Nat.le_trans len)) legal

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
