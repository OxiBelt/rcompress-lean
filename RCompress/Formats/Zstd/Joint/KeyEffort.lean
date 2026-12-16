import RCompress.Formats.Zstd.Joint.KeySelect

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.Plane
open Octets

def touches (t : Columns) (q : Octets) (i : Nat) : List Plane → Nat
  | [] => 0
  | p::ps => if pass t q p i then 1 + touches t q i ps else 1

def levels (t : Columns) (q : Octets) : List Plane → List Nat → List Nat
  | [], _ => []
  | p::ps, ids => ids.length :: levels t q ps (ids.filter (pass t q p))

def scalarCost (t : Columns) (q : Octets) (ps : List Plane) (ids : List Nat) :=
  (ids.map (fun i => touches t q i ps)).sum

variable (t : Columns) (q : Octets) (ps : List Plane) (ids : List Nat)

theorem charge (p : Plane) :
    scalarCost t q (p::ps) ids =
      ids.length + scalarCost t q ps (ids.filter (pass t q p)) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    simp only [scalarCost,List.map_cons,List.sum_cons,List.filter_cons,
      List.length_cons,touches] at ih ⊢
    split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega

theorem exact : (levels t q ps ids).sum = scalarCost t q ps ids := by
  induction ps generalizing ids with
  | nil =>
    induction ids with
    | nil => rfl
    | cons i is ih =>
      simp only [levels,scalarCost,List.map_cons,List.sum_cons,touches] at ih ⊢
      omega
  | cons p ps ih => rw [levels,List.sum_cons,ih,charge]

theorem upper : scalarCost t q ps ids ≤ ps.length*ids.length := by
  induction ps generalizing ids with
  | nil => rw [← exact];exact Nat.zero_le _
  | cons p ps ih =>
    rw [charge,List.length_cons,Nat.succ_mul]
    have h := Nat.le_trans (ih (ids.filter (pass t q p)))
      (Nat.mul_le_mul_left _ (List.length_filter_le ..))
    omega

theorem lower : ps.length*(select t q ps ids).length ≤ scalarCost t q ps ids := by
  induction ps generalizing ids with
  | nil => simp
  | cons p ps ih =>
    rw [charge,List.length_cons,Nat.succ_mul,select]
    have h := ih (ids.filter (pass t q p))
    have le : (select t q ps (ids.filter (pass t q p))).length ≤ ids.length := by
      rw [once]
      exact Nat.le_trans (List.length_filter_le ..) (List.length_filter_le ..)
    omega

/-- Ideal compaction before each byte round, with no cross-query sharing. -/
def batches (width : Nat) (xs : List Nat) := (xs.map fun n => (n+width-1)/width).sum

theorem padded {w : Nat} (pos : 0 < w) (xs : List Nat) :
    xs.sum ≤ w * batches w xs ∧ w * batches w xs ≤ xs.sum + xs.length*(w-1) := by
  induction xs with
  | nil => simp [batches]
  | cons n ns ih =>
    have div := Nat.mod_add_div (n+w-1) w
    have tail := Nat.mod_lt (n+w-1) pos
    unfold batches at ih ⊢
    rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,
      List.length_cons,Nat.succ_mul]
    omega

theorem limits {w : Nat} (pos : 0 < w) :
    (scalarCost t q ps ids ≤ w * batches w (levels t q ps ids)) ∧
    w * batches w (levels t q ps ids) ≤ scalarCost t q ps ids + ps.length*(w-1) := by
  have size : (levels t q ps ids).length = ps.length := by
    induction ps generalizing ids with
    | nil => rfl
    | cons p ps ih => rw [levels,List.length_cons,List.length_cons,ih]
  rw [← exact,← size] <;> exact padded pos _

end RCompress.Zstd.Joined.Stored.Compact.Layout.Plane
