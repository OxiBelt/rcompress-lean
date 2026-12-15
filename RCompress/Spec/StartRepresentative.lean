import RCompress.Formats.Deflate.IntrinsicFloor
import RCompress.Prefix.MassSubset

namespace RCompress.Deflate.Describe.Obligation
open PrefixCode RCompress.Deflate.Dynamic

def pool (p : Prices) := [0,17,18].filter (fun i => decide (0 < p i))
def cheapest (p : Prices) := ((pool p).minOn? p).getD 0
def index (p : Prices) (s : Nat) := if s = 0 then cheapest p else s
def reduce (p : Prices) (s : Nat) := p (index p s)

variable {p : Prices} {i : Nat}

theorem options (p : Prices) : cheapest p = 0 ∨ cheapest p = 17 ∨ cheapest p = 18 := by
  cases hit : (pool p).minOn? p with
  | none => simp [cheapest,hit]
  | some a =>
    have := (List.mem_filter.mp (List.minOn?_mem hit)).1
    simpa [cheapest,hit] using this

theorem represents (family : i = 0 ∨ i = 17 ∨ i = 18) (live : 0 < p i) :
    0 < p (cheapest p) ∧ p (cheapest p) ≤ p i := by
  have mem : i ∈ pool p := List.mem_filter.mpr ⟨by simpa using family,decide_eq_true live⟩
  have hit := List.minOn?_eq_some_minOn (f := p) (List.ne_nil_of_mem mem)
  rw [cheapest,hit,Option.getD_some]
  exact ⟨of_decide_eq_true (List.mem_filter.mp (List.minOn?_mem hit)).2,
    List.apply_minOn_le_of_mem mem⟩

def indices (p : Prices) := (List.range 16).map (index p)

theorem unique (p : Prices) : (indices p).Nodup := by
  rw [indices,List.Nodup,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b low high ne
  have := List.mem_range.mp low
  have := List.mem_range.mp high
  have := options p
  unfold index
  grind

theorem small (p : Prices) (t : Nat) (mem : t ∈ indices p) : t < 19 := by
  obtain ⟨s,bound,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp bound
  have := options p
  unfold index
  split <;> omega

end RCompress.Deflate.Describe.Obligation
