import RCompress.Formats.Zstd.Catalogue.Allocation.FrequencyCache

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def table : List Nat → List Nat → Counts
  | i::ids, j::slots => (table ids slots).insert i j
  | _,_ => {}

def prepare (fs : List Frame) (ids pool : List Nat) :=
  let stats := census fs
  table (prioritize (fun i => stats.getD i 0) ids) (cheapest pool)

def cached (t : Counts) : Route := fun i => t.getD i i

theorem tableEq (ids pool : List Nat) : cached (table ids pool) = pairUp ids pool := by
  funext i
  induction ids generalizing pool with
  | nil => simp [cached,table,pairUp,Std.TreeMap.getD_eq_getD_getElem?]
  | cons a ids ih =>
    cases pool with
    | nil => simp [cached,table,pairUp,Std.TreeMap.getD_eq_getD_getElem?]
    | cons b pool =>
      have same := ih pool
      unfold cached at same ⊢
      rw [table,Std.TreeMap.getD_insert,same,pairUp]
      by_cases eq : a = i
      · simp [eq]
      · simp [eq,Ne.symm eq]

theorem tableSize (ids pool : List Nat) :
    (table ids pool).size ≤ min ids.length pool.length := by
  induction ids generalizing pool with
  | nil => simp [table]
  | cons a ids ih =>
    cases pool with
    | nil => simp [table]
    | cons b pool =>
      have old := ih pool
      have add := Std.TreeMap.size_insert_le (t := table ids pool) (k := a) (v := b)
      rw [table,List.length_cons,List.length_cons]
      omega

theorem cachedEq (fs : List Frame) (ids pool : List Nat) :
    cached (prepare fs ids pool) = solve fs ids pool := by
  rw [prepare,byTree,tableEq,solve]

theorem preparedSize (fs : List Frame) (ids pool : List Nat) :
    (prepare fs ids pool).size ≤ min ids.length pool.length := by
  rw [prepare,byTree]
  apply Nat.le_trans (tableSize ..)
  rw [(prioritizePerm ..).length_eq,(cheapestPerm ..).length_eq]
  exact Nat.le_refl _

end RCompress.Zstd.Catalogue.Allocation
