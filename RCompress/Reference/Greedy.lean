import RCompress.Oracle.Paths

namespace RCompress.LZ

theorem full_nonempty (p : Limits) (h s : Bytes) (ne : s ≠ []) : full p h s ≠ [] := by
  cases s with
  | nil => contradiction
  | cons b _ => exact List.ne_nil_of_mem (a := Token.lit b) (mem_full.mpr rfl)

def longest (p : Limits) (h s : Bytes) (ne : s ≠ []) : Token :=
  (full p h s).maxOn Token.size (full_nonempty p h s ne)

theorem longest_valid (p : Limits) (h s : Bytes) (ne : s ≠ []) :
    Step p h (longest p h s ne) (s.take (longest p h s ne).size) :=
  mem_full.mp List.maxOn_mem

theorem longest_max {p : Limits} {h s : Bytes} (ne : s ≠ []) {t : Token}
    (valid : Step p h t (s.take t.size)) : t.size ≤ (longest p h s ne).size :=
  List.le_apply_maxOn_of_mem (mem_full.mpr valid)

theorem step_shortens {p : Limits} {h s : Bytes} {t : Token}
    (valid : Step p h t (s.take t.size)) : (s.drop t.size).length < s.length := by
  have h₁ := valid.positive
  have h₂ := valid.size
  simp only [List.length_take, List.length_drop] at *
  omega

/-- Baseline with exhaustive local match search and no lookahead. -/
def greedy (p : Limits) (h s : Bytes) : List Token :=
  if e : s = [] then [] else
    let t := longest p h s e
    t :: greedy p (h ++ s.take t.size) (s.drop t.size)
termination_by s.length
decreasing_by exact step_shortens (longest_valid ..)

theorem greedy_valid (p : Limits) (h s : Bytes) : Expands p h (greedy p h s) s := by
  rw [greedy]
  split
  next e => exact expands_nil.mpr e
  next e =>
    rw [expands_split]
    exact ⟨longest_valid .., greedy_valid _ _ _⟩
termination_by s.length
decreasing_by exact step_shortens (longest_valid ..)

end RCompress.LZ
