import RCompress.Formats.Deflate.Coupled.DetailedCensus

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

variable {p j : Nat} {s : Totals} {xs : List Nat}

theorem residual (cover : Cover p xs s j) (none : s.direct = 0) :
    ∃ a b, xs = List.replicate a p ++ List.replicate b 0 := by
  induction cover with
  | nil => exact ⟨0,0,rfl⟩
  | @step p w n t l ys u m hd _ ih =>
    simp only [Totals.plus] at none
    obtain ⟨a,b,rfl⟩ := ih (by omega)
    by_cases zero : w = 0
    · subst w
      exact ⟨0,n+(a+b),by simp [List.replicate_append_replicate]⟩
    have same : w = p := by have := hd.2.2.2.2.1 (by omega);omega
    subst w
    exact ⟨n+a,b,by rw [← List.append_assoc,List.replicate_append_replicate]⟩

theorem segment (cover : Cover p xs s j) (fresh : p = 0) (one : s.direct ≤ 1) :
    ∃ a b c v, 0 < v ∧ xs = List.replicate a 0 ++ List.replicate b v ++ List.replicate c 0 := by
  induction cover with
  | nil => exact ⟨0,0,0,1,by decide,rfl⟩
  | @step p w n t l ys u m hd tail ih =>
    simp only [Totals.plus] at one
    by_cases zero : w = 0
    · obtain ⟨a,b,c,v,pos,rfl⟩ := ih zero (by omega)
      subst w
      exact ⟨n+a,b,c,v,pos,by rw [← List.append_assoc,← List.append_assoc,
        List.replicate_append_replicate]⟩
    have start := hd.2.2.2.2.1 (by omega) (by omega)
    obtain ⟨a,b,rfl⟩ := residual tail (by omega)
    refine ⟨0,n+a,b,w,by omega,?_⟩
    rw [← List.append_assoc,List.replicate_append_replicate]
    rfl

theorem inside {a b c v i : Nat} (live : 0 < v) :
    0 < width (List.replicate a 0 ++ List.replicate b v ++ List.replicate c 0) i ↔
      a ≤ i ∧ i < a+b := by
  simp only [width,List.getElem?_append,List.length_append,List.length_replicate,
    List.getElem?_replicate]
  repeat' first | omega | split | simp only [Option.getD_some,Option.getD_none]

theorem regular {ll dd : List Nat} {i : Nat} (cover : Cover 0 (ll++dd) s j)
    (one : s.direct ≤ 1) (lit : 0 < width ll i) (last : 0 < width ll 256) :
    (∃ v, ∀ w ∈ ll, 0 < w → w = v) ∧
    (∀ k, i ≤ k → k ≤ 256 → 0 < width ll k) := by
  obtain ⟨a,b,c,v,pos,e⟩ := segment cover rfl one
  constructor
  · refine ⟨v,?_⟩
    intro w mem on
    have hit := List.mem_append_left dd mem
    rw [e] at hit
    simp only [List.mem_append,List.mem_replicate] at hit
    omega
  · have eq (k : Nat) (bound : k < ll.length) :
        0 < width ll k ↔ a ≤ k ∧ k < a+b := by
      have right := inside (a := a) (b := b) (c := c) (i := k) pos
      rw [← e,width,List.getElem?_append_left bound] at right
      exact right
    have high := width_pos last
    have left := (eq i (width_pos lit)).mp lit
    have right := (eq 256 high).mp last
    intro k low hi
    exact (eq k (by omega)).mpr (by omega)

end RCompress.Deflate.Coupled.Band
