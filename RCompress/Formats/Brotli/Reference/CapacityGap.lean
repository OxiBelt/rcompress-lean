import RCompress.Formats.Brotli.Reference.ComponentPrice

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

abbrev fullCapacity := 8355840
abbrev almost := 8323072
def Full (n : Nat) (d : Dictionary) :=
  population d.words.depths n = 32768 ∧ d.transforms.size = 255

theorem sizes {d : Dictionary} (ok : wellFormed d) (n : Nat) :
    population d.words.depths n = 32768 ∨ population d.words.depths n ≤ 16384 := by
  have upper : (d.words.depths[n]?).getD 0 ≤ 15 := by
    cases h : d.words.depths[n]? with
    | none => decide
    | some v => exact ok.2.1 _ (List.mem_of_getElem? h)
  simp only [population]
  split
  · exact .inr (Nat.zero_le _)
  next =>
    by_cases eq : (d.words.depths[n]?).getD 0 = 15
    · exact .inl (by rw [eq])
    · exact .inr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : _ ≤ 14))

theorem dichotomy {d : Dictionary} (ok : wellFormed d) (n : Nat) :
    Full n d ∨ d.capacity n ≤ almost := by
  have cap := ok.2.2.1
  rcases sizes ok n with equal|small
  · by_cases all : d.transforms.size = 255
    · exact .inl ⟨equal,all⟩
    · exact .inr (Nat.mul_le_mul (Nat.le_of_eq equal) (by omega : d.transforms.size ≤ 254))
  · exact .inr (Nat.le_trans (Nat.mul_le_mul small cap) (by decide))

theorem lowMass {ds : List Dictionary} {n : Nat}
    (good : ∀ d ∈ ds, wellFormed d) (none : ∀ d ∈ ds, ¬ Full n d) :
    mass n ds ≤ ds.length*almost := by
  induction ds with
  | nil => simp [mass]
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp good
    obtain ⟨x,y⟩ := List.forall_mem_cons.mp none
    rw [mass,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih tail y) ((dichotomy head n).resolve_left x)

theorem deficit {ds : List Dictionary} {n : Nat} {d : Dictionary}
    (good : ∀ v ∈ ds, wellFormed v) (hit : d ∈ ds) (missing : ¬ Full n d) :
    mass n ds+32768 ≤ ds.length*fullCapacity := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp good
    rw [mass,List.length_cons,Nat.succ_mul]
    rcases List.mem_cons.mp hit with rfl|later
    · have cap := (dichotomy head n).resolve_left missing
      have rest := limit n tail
      unfold almost at cap
      unfold fullCapacity
      omega
    · have rest := ih tail later
      have high := capacity_bound head n
      unfold fullCapacity at rest ⊢
      omega

end Boundary

end RCompress.Brotli.Singleton
