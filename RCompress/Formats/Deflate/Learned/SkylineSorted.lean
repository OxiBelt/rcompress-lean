import RCompress.Formats.Deflate.Learned.SkylineBuckets

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic

def Sorted (b : Books) (w : Nat) (ds : List Nat) :=
  (∀ d ∈ ds, Live b d) ∧ ds.Pairwise (fun x y => key b w x < key b w y)

namespace Bank
variable {b : Books} {w d : Nat} {q : State} {ds : List Nat}

def compact (q : State) : List Nat := q.toList.filterMap id

theorem lookup (ok : Valid b w ds q) (hit : d ∈ compact q) :
    d ∈ ds ∧ Live b d := by
  obtain ⟨o,mem,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
  change o = some d at eq
  rw [Array.getElem?_toList,eq] at atI
  obtain ⟨present,live,_⟩ := ok.member i d atI
  exact ⟨present,live⟩

theorem complete (ok : Valid b w ds q) (mem : d ∈ ds) (live : Live b d) :
    ∃ e ∈ compact q, Beats b w e d := by
  obtain ⟨e,found,better⟩ := ok.cover d mem live
  exact ⟨e,List.mem_filterMap.mpr ⟨some e,List.mem_iff_getElem?.mpr ⟨_,
    by rw [Array.getElem?_toList];exact found⟩,rfl⟩,better⟩

theorem size (ok : Valid b w ds q) : (compact q).length ≤ slots w := by
  have bound := List.length_filterMap_le (id : Option Nat → Option Nat) q.toList
  rw [← ok.size]
  exact bound

theorem ranked (ok : Valid b w ds q) : Sorted b w (compact q) := by
  refine ⟨fun _ hit => (lookup ok hit).2,?_⟩
  rw [compact,List.pairwise_filterMap,List.pairwise_iff_getElem]
  intro i j hi hj lt x first y last
  change q.toList[i] = some x at first
  change q.toList[j] = some y at last
  have low := List.getElem?_eq_getElem hi
  have high := List.getElem?_eq_getElem hj
  rw [Array.getElem?_toList,first] at low
  rw [Array.getElem?_toList,last] at high
  rw [(ok.member _ _ low).2.2,(ok.member _ _ high).2.2]
  exact lt

def partialSet (b : Books) (w : Nat) (ds : List Nat) := compact (build b w ds)

theorem collected (b : Books) (w : Nat) (ds : List Nat) :
    let ys := partialSet b w ds
    Sorted b w ys ∧ ys.length ≤ slots w ∧ ys ⊆ ds ∧
    ∀ d ∈ ds, Live b d → ∃ e ∈ ys, Beats b w e d := by
  have ok := result b w ds
  exact ⟨ranked ok,size ok,fun _ h => (lookup ok h).1,fun _ h live => complete ok h live⟩

end Bank
end RCompress.Deflate.Learned.Skyline
