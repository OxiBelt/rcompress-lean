import RCompress.Formats.Zstd.Catalogue.Allocation.DisplacedSlot

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def invoice (price : Nat → Nat) : List Nat → List Nat → Nat
  | n::ns, i::is => n * price i + invoice price ns is
  | _,_ => 0

variable {u v a b : Nat} {ns ys : List Nat} {price : Nat → Nat}

theorem exchange (freq : v ≤ u) (width : price a ≤ price b) :
    u*price a + v*price b ≤ u*price b + v*price a := by
  have e := Nat.mul_le_mul_right (price b-price a) freq
  have m := Nat.mul_le_mul_left u width
  have n := Nat.mul_le_mul_left v width
  rw [Nat.mul_sub,Nat.mul_sub] at e
  omega

theorem gain (freq : v ≤ u) (width : price a ≤ price b) :
    u*price b + v*price a = u*price a + v*price b + (u-v)*(price b-price a) := by
  have step := exchange freq width
  have m := Nat.mul_le_mul_left u width
  have n := Nat.mul_le_mul_left v width
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
  omega

theorem moveLE (unique : ys.Nodup) (freq : ∀ n ∈ ns, n ≤ u)
    (width : price a ≤ price b) :
    u * price a + invoice price ns (ys.map (displace a b)) ≤
      u * price b + invoice price ns ys := by
  induction ns generalizing ys with
  | nil =>
    simp only [invoice,Nat.add_zero]
    exact Nat.mul_le_mul_left _ width
  | cons n ns ih =>
    obtain ⟨low,rest⟩ := List.forall_mem_cons.mp freq
    cases ys with
    | nil => simpa [invoice] using Nat.mul_le_mul_left u width
    | cons y ys =>
      obtain ⟨free,tail⟩ := List.nodup_cons.mp unique
      rw [List.map_cons,invoice,invoice]
      by_cases same : y = a
      · subst y
        have swap := exchange low width
        rw [unmoved free,displace,ite_eq_left rfl]
        omega
      · have step := ih tail rest
        rw [displace,ite_eq_right same]
        omega

end RCompress.Zstd.Catalogue.Allocation
