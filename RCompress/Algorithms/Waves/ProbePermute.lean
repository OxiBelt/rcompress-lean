import RCompress.Algorithms.Waves.ProbeNormal

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {α : Type} [BEq α] [LawfulBEq α]

def enumerate : Nat → List α → List (List α)
  | 0,_ => [[]]
  | n+1,xs => xs.flatMap fun x => (enumerate n (xs.erase x)).map (x::·)

theorem permutations {xs ys : List α} {n : Nat} (size : xs.length = n) :
    ys ∈ enumerate n xs ↔ ys.Perm xs := by
  induction n generalizing xs ys with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp size
    simp [enumerate]
  | succ n ih =>
    rw [enumerate,List.mem_flatMap]
    constructor
    · rintro ⟨x,mem,more⟩
      obtain ⟨tail,inRest,rfl⟩ := List.mem_map.mp more
      have len : (xs.erase x).length = n := by rw [List.length_erase_of_mem mem,size];omega
      exact (List.Perm.cons _ ((ih len).mp inRest)).trans (List.perm_cons_erase mem).symm
    · intro yes
      cases ys with
      | nil =>
        have := yes.length_eq
        simp [size] at this
      | cons x tail =>
        have seen : x ∈ xs := yes.mem_iff.mp List.mem_cons_self
        have len : (xs.erase x).length = n := by rw [List.length_erase_of_mem seen,size];omega
        exact ⟨x,seen,List.mem_map.mpr ⟨tail,
          (ih len).mpr (yes.trans (List.perm_cons_erase seen)).cons_inv,rfl⟩⟩

def orders (n : Nat) : List (List (Key n)) := enumerate n (edges n)

theorem catalogue {n : Nat} {xs : List (Key n)} :
    xs ∈ orders n ↔ xs.Perm (edges n) :=
  permutations (by simp [edges])

end RCompress.LZ.Wave.Joint.Probe.Normal
