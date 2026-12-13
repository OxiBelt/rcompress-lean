import RCompress.Cost.CacheMinimal

namespace RCompress.Brotli.Encode.Cache

structure Row where
  selected : List Slot
  same : Fin 24
  different : Fin 24

def tabulate (s : Shape) : Row :=
  ⟨s.slots,(s.tick true).rank,(s.tick false).rank⟩

def table := Array.ofFn fun i : Fin 24 => tabulate (shape i)

theorem rows : table.size = 24 := Array.size_ofFn

def row (s : Shape) : Row := table[s.rank.val]'(by rw [rows];exact s.rank.isLt)

theorem row_eq (s : Shape) : row s = tabulate s := by
  simp [row,table,shape_rank]

def fast (v : Live) : Phrase → Live
  | .tail _ => v
  | .back _ d _ =>
    let entry := row v.allowed
    let index := if d = v.base.last then entry.same else entry.different
    ⟨move v.base d,shape index⟩

theorem fast_eq (v : Live) (q : Phrase) : fast v q = v.next q := by
  cases q with
  | tail => rfl
  | back _ d _ =>
    by_cases eq : d = v.base.last <;> simp [fast,Live.next,row_eq,tabulate,eq,shape_rank]

theorem membership (s : Shape) (i : Slot) : i ∈ (row s).selected ↔ s.enabled i := by
  simp [row_eq,tabulate,Shape.slots]

theorem row_size (s : Shape) : 1 ≤ (row s).selected.length ∧ (row s).selected.length ≤ 8 := by
  have live : (7 : Slot) ∈ (row s).selected := (membership s _).mpr rfl
  refine ⟨List.length_pos_iff.mpr (List.ne_nil_of_mem live),?_⟩
  rw [row_eq,tabulate]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)

theorem total : ((List.finRange 24).map (fun i => (shape i).slots.length)).sum = 108 :=
  by decide +kernel

/-- An exact state ID for the enabled-set queries needs five bits.
    The three-bit bound concerns one allocated history, not this set. -/
theorem set_bound {n : Nat} (code : Shape → Fin n) (test : Fin n → Slot → Bool)
    (exact : ∀ s i, test (code s) i = s.enabled i) : 24 ≤ n := by
  let names := (List.finRange 24).map (fun k => code (shape k))
  have distinct : names.Nodup := by
    unfold names
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp ?_ (List.nodup_finRange 24)
    intro i j h collision
    have same := distinguishes (s := shape i) (t := shape j) (fun index =>
      ((exact _ index).symm.trans (by rw [collision,exact])))
    have := congrArg Shape.rank same
    rw [rank_shape,rank_shape] at this
    exact h this
  have bound := distinct.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  simpa [names] using bound

end RCompress.Brotli.Encode.Cache
