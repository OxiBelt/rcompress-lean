import RCompress.Algorithms.RunEnds
import RCompress.Algorithms.SuffixTable

/-!
Change the index at a position-dependent length threshold. The upper
row must include every old source above that threshold. It may have
arbitrarily many false positives. Full byte checks and the original
distance window are still mandatory.
-/
namespace RCompress.LZ
open HashIndex

structure Secondary (g : Graph) where
  cutoff : Nat → Nat
  links : Index
  sorted : ∀ i, (row links i).Pairwise (· > ·)
  earlier : ∀ i x, x ∈ row links i → x < i
  retains : ∀ i d n, g.Allowed i (.copy d n) → cutoff i < n → i-d ∈ row links i

namespace Secondary

variable {g : Graph} {slotCount : Nat}

def make (g : Graph) (cutoff key : Nat → Nat) (slots : Nat)
    (range : ∀ i, key i < slots)
    (safe : ∀ i d n, g.Allowed i (.copy d n) → cutoff i < n → key (i-d) = key i) :
    Secondary g :=
  let links := (fill key (begin slots) 0 g.input.size).links
  have exactIndex : links.size = g.input.size ∧
      ∀ i < g.input.size, row links i = HashIndex.earlier key (key i) i := by
    have proof := (initial key slots).filled range g.input.size
    rw [Nat.zero_add] at proof
    exact ⟨proof.2.1,fun j lt => by simp [row,links,proof.2.2.2 j lt]⟩
  { cutoff,links
    sorted := by
      intro i
      by_cases live : i < g.input.size
      · rw [exactIndex.2 i live]
        exact earlier_order ..
      · simp [row,Array.getElem?_eq_none (by omega : links.size ≤ i)]
    earlier := by
      intro i x mem
      by_cases live : i < g.input.size
      · rw [exactIndex.2 i live,earlier_iff] at mem;exact mem.1
      · simp [row,Array.getElem?_eq_none (by omega : links.size ≤ i)] at mem
    retains := by
      intro i d n ok long
      obtain ⟨range,pos,back,fit,_⟩ := edge_copy.mp ok.1
      have := range.2.1
      rw [exactIndex.2 i (by omega),earlier_iff]
      exact ⟨by omega,safe i d n ok long⟩ }

def first (aux : Secondary g) (i : Nat) :=
  {g with limits.maxLength := min (aux.cutoff i) g.limits.maxLength}

def second (aux : Secondary g) (i : Nat) : Graph :=
  {g with
    limits.minLength := max (aux.cutoff i+1) g.limits.minLength
    index := aux.links
    depth := g.limits.window}

theorem first_subset (aux : Secondary g) (i : Nat) {d n : Nat}
    (range : Range (aux.first i).limits d n) : Range g.limits d n := by
  simp only [first,Range] at *
  omega

theorem second_subset (aux : Secondary g) (i : Nat) {d n : Nat}
    (range : Range (aux.second i).limits d n) : Range g.limits d n := by
  simp only [second,Range] at *
  omega

theorem full_second {a : Buffer} {p : Limits} {slots : Nat}
    (aux : Secondary (Graph.indexed p a slots p.window)) {i d n : Nat}
    (minimum : 3 ≤ p.minLength) :
    (aux.second i).Allowed i (.copy d n) ↔
      (Graph.indexed p a slots p.window).Allowed i (.copy d n) ∧ aux.cutoff i < n := by
  constructor
  · rintro ⟨edge,_⟩
    have h := edge_copy.mp edge
    have beyond := h.1.2.2.1
    exact ⟨(Graph.full_iff minimum (Nat.le_refl _)).mpr
      (edge_copy.mpr ⟨aux.second_subset i h.1,h.2⟩),
      Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_left ..) beyond)⟩
  · rintro ⟨ok,long⟩
    obtain ⟨legal,pos,inside,fit,word⟩ := edge_copy.mp ok.1
    refine ⟨edge_copy.mpr ⟨?_,pos,inside,fit,word⟩,?_⟩
    · exact ⟨legal.1,legal.2.1,Nat.max_le.mpr ⟨long,legal.2.2.1⟩,legal.2.2.2⟩
    · have mem := aux.retains _ _ _ ok long
      have : ∀ x ∈ row aux.links i, x < i := aux.earlier i
      exact Graph.near (aux.sorted i) this mem
        (Nat.le_trans (Nat.le_of_eq (Nat.sub_sub_self inside)) legal.1)

theorem first_iff (aux : Secondary g) {i d n : Nat} :
    (aux.first i).Allowed i (.copy d n) ↔ g.Allowed i (.copy d n) ∧ n ≤ aux.cutoff i := by
  simp only [Graph.Allowed,edge_copy,first,Graph.visits,Range]
  grind

theorem split_iff {a : Buffer} {p : Limits} {slots : Nat}
    (aux : Secondary (Graph.indexed p a slots p.window)) (minimum : 3 ≤ p.minLength)
    (i : Nat) (t : Token) :
    (Graph.indexed p a slots p.window).Allowed i t ↔
    (aux.first i).Allowed i t ∨ (aux.second i).Allowed i t := by
  cases t with
  | lit => simp [Graph.Allowed,literal,first,second]
  | copy d n =>
    rw [first_iff,full_second aux minimum]
    grind

end Secondary
end RCompress.LZ
