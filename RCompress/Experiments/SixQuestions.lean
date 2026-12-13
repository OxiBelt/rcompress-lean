import RCompress.Algorithms.TicketMemo
import RCompress.Algorithms.Freeze
import RCompress.Formats.Brotli.OptimalBook

namespace RCompress.Brotli.Encode.Optimal.Burst.Exhibit
open Cache Columns Wire PrefixCode

def prior : Recent := ⟨4,5,4,11⟩

/-- Total ticket prices in the order 1, 10, 2, 3, 17. The last
    tag has one extra bit. -/
def widths (ns : List Nat) : List Nat :=
  let v := ns[4]?.getD 0
  [6,ns[0]?.getD 0,ns[2]?.getD 0,ns[3]?.getD 0] ++
    List.replicate 6 0 ++ [ns[1]?.getD 0] ++
    List.replicate 6 0 ++ [v-1] ++ List.replicate (32 - 2^(6-v)) 6

def bids (ns : List Nat) : Rates where
  commands i := if i = 128 ∨ i = 160 then some 1 else none
  distances i := Run.posted (width (widths ns) i)

def results (p : Rates) : List Nat :=
  (List.finRange 8).map fun i => (chosen (shared {} p prior) i).code

def rows : List (List Nat) :=
  [[3,4,5,6,2],
   [4,5,6,2,3],
   [5,6,3,2,4],
   [6,4,3,2,5],
   [4,6,3,2,5],
   [4,5,3,2,6],
   [5,3,6,2,4],
   [6,3,4,2,5],
   [5,3,4,2,6],
   [3,5,6,2,4],
   [3,6,4,2,5],
   [3,5,4,2,6],
   [3,4,5,2,6],
   [4,5,2,6,3],
   [5,6,2,3,4],
   [6,4,2,3,5],
   [4,6,2,3,5],
   [4,5,2,3,6],
   [5,3,2,6,4],
   [6,3,2,4,5],
   [5,3,2,4,6],
   [3,5,2,6,4],
   [3,6,2,4,5],
   [3,5,2,4,6],
   [3,4,2,5,6],
   [4,2,5,6,3],
   [5,2,6,3,4],
   [6,2,4,3,5],
   [5,2,4,3,6],
   [4,2,5,3,6],
   [5,2,3,6,4],
   [6,2,3,4,5],
   [5,2,3,4,6],
   [4,2,3,5,6],
   [2,4,5,6,3],
   [2,5,6,3,4],
   [2,6,4,3,5],
   [2,5,4,3,6],
   [2,4,5,3,6],
   [2,5,3,6,4],
   [2,6,3,4,5],
   [2,5,3,4,6],
   [2,4,3,5,6],
   [2,3,4,5,6]]

def examples := rows.map (fun a => results (bids a))

set_option maxHeartbeats 2000000 in
theorem distinct : examples.Nodup := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem complete : ∀ x ∈ rows, (widths x).length ≤ 64 ∧ Fits (widths x) 15 ∧
    used (widths x) 15 = 32768 := by decide +kernel

theorem encodable {x : List Nat} (mem : x ∈ rows) :
    ∃ bits c, Run.describe 64 (widths x) = some bits ∧ (prefixCode 64).accepts c bits ∧
      Run.Known c (bids x).distances := by
  obtain ⟨lo,fit,full⟩ := complete _ mem
  obtain ⟨bits,yes,⟨⟨c,read,h⟩,_⟩,_⟩ := Run.optimal_description lo fit full
  refine ⟨_,_,yes,read,?_⟩
  intro i k
  have same := h.has i
  simp only [bids,Run.posted]
  split
  next inactive => simp [same.1,inactive]
  next active =>
    have pos : 0 < width (widths x) i := by omega
    simp [same.1,pos,same.2 (same.1.mpr pos),eq_comm]

theorem capacity {k : Nat} {outputs : List (List Nat)}
    (all : ∀ x ∈ rows, results (bids x) ∈ outputs) (size : outputs.length ≤ 2^k) :
    6 ≤ k := by
  have subset : examples ⊆ outputs := by
    intro y hit
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hit
    exact all _ mem
  have low : 44 ≤ outputs.length := distinct.length_le_of_subset subset
  by_cases h : k ≤ 5
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · omega

end RCompress.Brotli.Encode.Optimal.Burst.Exhibit
