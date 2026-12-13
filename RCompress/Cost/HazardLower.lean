import RCompress.Cost.CleanProof
import RCompress.Experiments.HazardFamily

namespace RCompress.LZ.Demand.Hazard

variable {W L cap slots d l : Nat}

def jobs (d l : Nat) : List Query :=
  [⟨d,.copy d l,l⟩,⟨d,.copy d l,l-1⟩,⟨d+l,.copy 1 3,3⟩]

theorem realize {cap : Nat} {prop : List Query → Prop}
    (valid : ∀ h ts x, Expands ⟨W,3,L⟩ h ts x →
      prop (solve cap (List.length h) ts (last (h.length+x.length))).plan)
    (lo : 0 < d) (hi : d ≤ W) (least : 3 ≤ l) (most : l ≤ L) :
    prop (jobs d l) := by
  let h : Bytes := List.replicate d 0
  have len : h.length = d := List.length_replicate
  let xs := periodic h d l
  let ys := periodic (h++xs) 1 3
  have a : Step ⟨W,3,L⟩ h (.copy d l) xs :=
    ⟨⟨hi,by omega,least,most⟩,periodic_length,periodic_spec lo (by omega)⟩
  have b : Step ⟨W,3,L⟩ (h++xs) (.copy 1 3) ys :=
    ⟨⟨by change 1 ≤ W;omega,by decide,by change 3 ≤ 3;decide,
      by change 3 ≤ L;omega⟩,periodic_length,
      periodic_spec (by decide) (by rw [List.length_append];omega)⟩
  have run := Expands.cons a (Expands.cons b (Expands.nil _))
  have ok := valid h (twin d l) _ run
  simp only [len,List.append_nil,List.length_append,xs,ys,periodic_length,← Nat.add_assoc] at ok
  rw [topPair lo least] at ok
  exact ok

theorem distinct (valid : ∀ q ∈ jobs d l, Separate slots cap q) (pos : 0 < d) :
    d%slots ≠ 0 := by
  have pair := valid _ List.mem_cons_self
  have first (k : Nat) :
      d ∈ (Query.mk d (.copy d l) k).needs cap ∧
      0 ∈ (Query.mk d (.copy d l) k).needs cap := by
    simp only [Query.needs]
    split <;> simp
  have split := pair d (first l).1 0 (first l).2 (Nat.ne_of_gt pos)
  rwa [Nat.zero_mod] at split

theorem apart (valid : Safe slots cap (jobs d l)) : (d+l)%slots ≠ 0 := by
  have check : Clear slots cap ⟨d,.copy d l,l⟩ ⟨d,.copy d l,l-1⟩ :=
    (List.pairwise_cons.mp valid.2).1 _ List.mem_cons_self
  have e := check rfl 0 (by simp only [Query.needs];split <;> simp)
  rwa [Nat.zero_mod] at e

theorem minimum (window : 3 ≤ W) (length : 3 ≤ L) (count : 0 < slots) :
    Uniform ⟨W,3,L⟩ slots cap ↔ W+L < slots := by
  constructor
  · intro safe
    by_cases below : slots ≤ W
    · have e := distinct (realize (cap := cap) (prop := Safe slots cap) safe count below (Nat.le_refl 3) length).1 count
      exact False.elim (e (Nat.mod_self _))
    · apply Nat.lt_of_not_ge
      intro short
      let l := max 3 (slots-W)
      have le : l ≤ L := by unfold l;omega
      have lo : 3 ≤ l := Nat.le_max_left ..
      have pos : l < slots := by unfold l;omega
      have room : slots-l ≤ W := by unfold l;omega
      have e := apart (realize (cap := cap) (prop := Safe slots cap) safe (by omega : 0 < slots-l) room lo le)
      rw [Nat.sub_add_cancel (by omega),Nat.mod_self] at e
      exact e rfl
  · intro high
    apply largeEnough
    change W+max 1 L < slots
    omega

theorem standard (cap slots : Nat) (positive : 0 < slots) :
    Uniform ⟨32768,3,258⟩ slots cap ↔ 33027 ≤ slots :=
  minimum (by decide) (by decide) positive

end RCompress.LZ.Demand.Hazard
