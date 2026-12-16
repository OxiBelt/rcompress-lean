import RCompress.Formats.Zstd.Joint.KeyOrders

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.Plane
open Octets

def firsts (need : List Plane) : List Plane → List Plane
  | [] => []
  | p::ps => if p ∈ need then p :: firsts (need.erase p) ps else firsts need ps

theorem normalized {need ps : List Plane} (unique : need.Nodup) (covers : need ⊆ ps) :
    (firsts need ps).Perm need := by
  induction ps generalizing need with
  | nil =>
    have empty : need = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ h => by
      have := covers h;contradiction)
    rw [empty];exact .nil
  | cons p ps ih =>
    rw [firsts]
    split
    next seen =>
      have sub : need.erase p ⊆ ps := by
        intro q live
        rcases List.mem_cons.mp (covers (List.mem_of_mem_erase live)) with eq|tail
        · subst q;exact (unique.not_mem_erase live).elim
        exact tail
      exact (List.Perm.cons p (ih (unique.erase p) sub)).trans (List.perm_cons_erase seen).symm
    next old =>
      apply ih unique
      intro q live
      exact (List.mem_cons.mp (covers live)).resolve_left (fun eq => old (eq ▸ live))

theorem included {ps : List Plane} (complete : Complete ps) : firsts all ps ∈ menu :=
  orders.mpr (normalized (by decide) (fun p _ => complete p))

theorem skip (t : Columns) (q : Octets) (ids : List Nat) (need ps : List Plane)
    (past : ∀ p, p ∉ need → ∀ i ∈ ids, pass t q p i) :
    (levels t q (firsts need ps) ids).Sublist (levels t q ps ids) := by
  induction ps generalizing ids need with
  | nil => exact .slnil
  | cons p ps ih =>
    rw [firsts,levels]
    split
    next live =>
      rw [levels]
      apply List.Sublist.cons_cons
      apply ih
      intro z miss i hit
      obtain ⟨mem,kept⟩ := List.mem_filter.mp hit
      by_cases eq : z = p
      · subst z;exact kept
      · exact past z (mt (List.mem_erase_of_ne eq).mpr miss) i mem
    next old =>
      rw [List.filter_eq_self.mpr (past _ old)]
      exact List.Sublist.cons _ (ih ids need past)

theorem trace {ps : List Plane} (t : Columns) (q : Octets) (ids : List Nat) :
    (levels t q (firsts all ps) ids).Sublist (levels t q ps ids) :=
  skip t q ids all ps (fun p h => (h (full p)).elim)

theorem cheaper {xs ys : List Nat} (sub : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [List.sum_cons];omega
  | cons_cons x _ ih => rw [List.sum_cons,List.sum_cons];omega

theorem additive (f : Nat → Nat) (ps : List Plane)
    (t : Columns) (q : Octets) (ids : List Nat) :
    ((levels t q (firsts all ps) ids).map f).sum ≤ ((levels t q ps ids).map f).sum :=
  cheaper ((trace t q ids).map f)

end RCompress.Zstd.Joined.Stored.Compact.Layout.Plane
