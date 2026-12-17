import RCompress.Formats.Shared.Search.OptionalMinimum

import Std.Data.HashMap.Lemmas

namespace RCompress.Shared.Search
open Std

abbrev Directory (α : Type) [BEq α] [Hashable α] := HashMap α Nat

namespace Directory
variable {α : Type} [BEq α] [Hashable α]

def record (t : Directory α) (row : α × Nat) : Directory α :=
  let (k,r) := row
  t.insert k (min r (t[k]?.getD r))

def build (rows : List (α × Nat)) : Directory α := rows.foldl record ∅

variable [LawfulBEq α]

theorem update (t : Directory α) (a : α) (i : Nat) (q : α) (k : Nat) :
    Under (record t (a,i))[q]? k ↔ Under t[q]? k ∨ (a = q ∧ i ≤ k) := by
  simp only [record,HashMap.getElem?_insert,beq_iff_eq]
  by_cases eq : a = q
  · subst q
    cases t[a]? <;> simp <;> omega
  · simp [eq]

theorem fold (t : Directory α) (rows : List (α × Nat)) (q : α) (k : Nat) :
    Under (rows.foldl record t)[q]? k ↔
      Under t[q]? k ∨ ∃ i, (q,i) ∈ rows ∧ i ≤ k := by
  induction rows generalizing t with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨a,i⟩ := row
    rw [List.foldl_cons,ih,update]
    simp only [List.mem_cons,Prod.mk.injEq]
    simp [or_and_right,exists_or,and_assoc,or_assoc,eq_comm (a := q)]

theorem best (rows : List (α × Nat)) (q : α) :
    Minimum (build rows)[q]? (fun i => (q,i) ∈ rows) := by
  intro k
  rw [build,fold,HashMap.getElem?_empty,or_iff_right no]

theorem keys (rows : List (α × Nat)) (q : α) :
    q ∈ (build rows).keys ↔ ∃ i, (q,i) ∈ rows := by
  rw [HashMap.mem_keys,HashMap.mem_iff_isSome_getElem?,Option.isSome_iff_ne_none,ne_eq,
    (best rows q).absent,Classical.not_not]

theorem bound (rows : List (α × Nat)) : (build rows).size ≤ rows.length := by
  rw [← HashMap.length_keys]
  apply Nat.le_trans (HashMap.nodup_keys.length_le_of_subset
    (l₂ := rows.map Prod.fst) ?_)
  · simp
  · intro q h
    obtain ⟨i,hi⟩ := (keys rows q).mp h
    exact List.mem_map.mpr ⟨(q,i),hi,rfl⟩

end Directory

end RCompress.Shared.Search
