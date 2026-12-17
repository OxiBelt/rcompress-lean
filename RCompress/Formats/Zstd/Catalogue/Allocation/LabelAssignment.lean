import RCompress.Formats.Zstd.Catalogue.Relabel.BodySegments
import RCompress.Formats.Zstd.Catalogue.Allocation.OfferOrder

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def pairUp : List Nat → List Nat → Route
  | a::as, b::bs => fun i => if i = a then b else pairUp as bs i
  | _,_ => id

def Injects (ids pool : List Nat) (f : Route) :=
  (ids.map f).Nodup ∧ ids.map f ⊆ pool

variable {ids pool : List Nat} {i : Nat} {f : Route}

theorem pairImage (distinct : ids.Nodup) (enough : ids.length ≤ pool.length) :
    ids.map (pairUp ids pool) = pool.take ids.length := by
  induction ids generalizing pool with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨free,tail⟩ := List.nodup_cons.mp distinct
    cases pool with
    | nil => simp at enough
    | cons j rest =>
      have remaining : ids.map (pairUp (i::ids) (j::rest)) = ids.map (pairUp ids rest) := by
        apply List.map_congr_left
        intro a hit
        have ne : a ≠ i := by intro e;exact free (e ▸ hit)
        simp only [pairUp,ite_eq_right ne]
      rw [List.map_cons,remaining,ih tail (by simpa using enough),List.length_cons,
        List.take_succ_cons,pairUp]
      simp

theorem pairOther (miss : i ∉ ids) (pool : List Nat) : pairUp ids pool i = i := by
  induction ids generalizing pool with
  | nil => rfl
  | cons a ids ih =>
    cases pool with
    | nil => rfl
    | cons =>
      simp only [List.mem_cons,not_or] at miss
      simp only [pairUp,ite_eq_right miss.1,ih miss.2]

theorem injects (distinct : ids.Nodup) (unique : pool.Nodup)
    (enough : ids.length ≤ pool.length) : Injects ids pool (pairUp ids pool) := by
  rw [Injects,pairImage distinct enough]
  exact ⟨unique.sublist (List.take_sublist _ _),List.take_subset ..⟩

theorem Injects.permute {xs ys : List Nat} (ok : Injects ids pool f)
    (a : ids.Perm xs) (b : pool.Perm ys) : Injects xs ys f := by
  have source := a.map f
  exact ⟨source.nodup_iff.mp ok.1,fun _ mem => b.mem_iff.mp (ok.2 (source.mem_iff.mpr mem))⟩

end RCompress.Zstd.Catalogue.Allocation
