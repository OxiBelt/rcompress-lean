import RCompress.Formats.Zstd.Joint.KeyEffort

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.Plane

instance : LawfulBEq Plane where
  rfl := by intro u;cases u <;> rfl
  eq_of_beq := by intro u v h;cases u <;> cases v <;> first | rfl | contradiction

def generate : Nat → List Plane → List (List Plane)
  | 0,_ => [[]]
  | depth+1,ps => ps.flatMap fun p => (generate depth (ps.erase p)).map (p::·)

def menu := generate 5 all

theorem full_grid {depth : Nat} {ps xs : List Plane} (len : ps.length = depth) :
    xs ∈ generate depth ps ↔ xs.Perm ps := by
  induction depth generalizing xs ps with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero len
    subst ps
    simp [generate,List.perm_nil]
  | succ depth ih =>
    rw [generate,List.mem_flatMap]
    constructor
    · rintro ⟨p,hit,rest⟩
      obtain ⟨tail,ok,rfl⟩ := List.mem_map.mp rest
      have picked := List.perm_cons_erase hit
      have size := picked.length_eq
      rw [List.length_cons] at size
      exact (List.Perm.cons _ ((ih (by omega)).mp ok)).trans picked.symm
    · intro perm
      cases xs with
      | nil => have := perm.nil_eq;simp [← this] at len
      | cons x xs =>
        have hit := perm.mem_iff.mp (List.mem_cons_self (a := x))
        have picked := List.perm_cons_erase hit
        have size := picked.length_eq
        rw [List.length_cons] at size
        exact ⟨x,hit,List.mem_map.mpr
          ⟨xs,(ih (by omega)).mpr (perm.trans picked).cons_inv,rfl⟩⟩

theorem orders {ps : List Plane} : ps ∈ menu ↔ ps.Perm all :=
  full_grid (show all.length = 5 by rfl)

theorem complete {ps : List Plane} (hit : ps ∈ menu) : Complete ps :=
  fun p => (orders.mp hit).mem_iff.mpr (full p)

theorem count : menu.length = 120 := by decide +kernel

end RCompress.Zstd.Joined.Stored.Compact.Layout.Plane
