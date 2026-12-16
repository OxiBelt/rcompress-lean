import RCompress.Formats.Zstd.Templates.Schedule.LogOrdering

namespace RCompress.Zstd.Templates.Schedule
open Huffman

abbrev Rows := Array Ticket
def get (rows : Rows) (a : Origin) : Ticket := rows[a.val]?.getD {}

def patch (rows : Rows) : List (Origin × Ticket) → Rows
  | [] => rows
  | (a,t)::rest => patch (rows.setIfInBounds a.val t) rest

def changes (f : Profile) (j : Job) (n : Nat) :=
  (active j).map (fun a => (a,extend f j n a))

theorem patch_size (rows : Rows) (edits : List (Origin × Ticket)) :
    (patch rows edits).size = rows.size := by
  induction edits generalizing rows with
  | nil => rfl
  | cons p ps ih => rw [patch,ih,Array.size_setIfInBounds]

theorem lookup {rows : Rows} (full : rows.size = 241) (xs : List Origin)
    (next : Origin → Ticket) (a : Origin) :
    get (patch rows (xs.map (fun i => (i,next i)))) a =
      if a ∈ xs then next a else get rows a := by
  induction xs generalizing rows with
  | nil => simp [patch]
  | cons b bs ih =>
    rw [List.map_cons,patch,ih (by rw [Array.size_setIfInBounds,full])]
    by_cases later : a ∈ bs
    · simp [later]
    rw [ite_eq_right later]
    by_cases same : a = b
    · subst b
      rw [ite_eq_left List.mem_cons_self,get,Array.getElem?_setIfInBounds,
        ite_eq_left rfl,ite_eq_left (by omega),Option.getD_some]
    · have ne : a.val ≠ b.val := fun eq => same (Fin.ext eq)
      simp [get,Ne.symm ne,later,same]

end RCompress.Zstd.Templates.Schedule
