import RCompress.Pipeline.Mixed
import RCompress.Oracle.Paths

/-! Independent oracle enumerating every order, mode and active lane count. -/
namespace RCompress.LZ.Exchange

variable {a b n fuel : Nat} {ops : List Op}

def steps (a b n : Nat) : List Op :=
  (through (min n a)).map (Mode.direct, ·) ++
  (through (min n b)).map (Mode.indexed, ·)

theorem mem_steps {op : Op} : op ∈ steps a b n ↔ Legal a b op ∧ op.2 ≤ n := by
  obtain ⟨_|_, k⟩ := op <;> simp [steps, Legal, cap] <;> omega

def tilings (a b n : Nat) : Nat → List (List Op)
  | 0 => if n = 0 then [[]] else []
  | f+1 =>
    (if n = 0 then [[]] else []) ++
      (steps a b n).flatMap fun op => (tilings a b (n - op.2) f).map (op :: ·)

theorem tilings_iff : ops ∈ tilings a b n fuel ↔ Tiling a b n ops ∧ ops.length ≤ fuel := by
  induction fuel generalizing ops n with
  | zero =>
    by_cases e : n = 0 <;> cases ops <;> simp [tilings, Tiling, e, Ne.symm]
  | succ fuel ih =>
    cases ops with
    | nil =>
      by_cases e : n = 0 <;> simp [tilings, List.mem_flatMap, e, Tiling, Ne.symm]
    | cons op ops =>
      have no : op :: ops ∉ (if n = 0 then [[]] else []) := by split <;> simp
      rw [tilings, List.mem_append, or_iff_right no, List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, mem⟩
        obtain ⟨ys, hy, eq⟩ := List.mem_map.mp mem
        cases eq
        obtain ⟨legal, le⟩ := mem_steps.mp hx
        obtain ⟨⟨sum, tail⟩, len⟩ := ih.mp hy
        refine ⟨⟨by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩,
          Nat.succ_le_succ len⟩
        intro y h
        rcases List.mem_cons.mp h with rfl | later
        · exact legal
        · exact tail _ later
      · rintro ⟨⟨sum, valid⟩, len⟩
        simp only [List.map_cons, List.sum_cons] at sum
        refine ⟨op, mem_steps.mpr ⟨valid op (by simp), by omega⟩,
          List.mem_map.mpr ⟨ops, ih.mpr ⟨⟨by omega, ?_⟩, Nat.le_of_succ_le_succ len⟩, rfl⟩⟩
        exact fun x hx => valid x (List.mem_cons_of_mem _ hx)

theorem Tiling.length_bound (ok : Tiling a b n ops) : ops.length ≤ n := by
  obtain ⟨rfl, valid⟩ := ok
  induction ops with
  | nil => simp
  | cons op ops ih =>
    have pos := (valid op (List.mem_cons_self ..)).1
    have tail := ih fun x hx => valid x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

def allTilings (a b n : Nat) := tilings a b n n

theorem mem_allTilings : ops ∈ allTilings a b n ↔ Tiling a b n ops := by
  rw [allTilings, tilings_iff]
  exact ⟨And.left, fun ok => ⟨ok, ok.length_bound⟩⟩

theorem synthesis_attained (ha : 0 < a) (hb : 0 < b) (n u v : Nat) :
    synthesize a b n u v ∈ allTilings a b n :=
  mem_allTilings.mpr (render_valid ha hb n _)

end RCompress.LZ.Exchange
