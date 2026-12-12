import RCompress.Formats.Zstd.FSE.Description

/-! No holes, collisions or mass changes in FSE symbol spreading. -/
namespace RCompress.Zstd.FSE

def tickets (ps : Distribution) (start : Nat) :=
  (ps.zipIdx start).flatMap fun (p,s) => List.replicate p.toNat s

def reserves (ps : Distribution) (start : Nat) :=
  (ps.zipIdx start).filterMap fun (p,s) => if p = -1 then some s else none

def massAt (ps : Distribution) (s : Nat) := (ps[s]?.getD 0).natAbs

variable {log n s : Nat} {ps : Distribution}

theorem tickets_cons (x : Int) (ps : Distribution) (k : Nat) :
    tickets (x :: ps) k = List.replicate x.toNat k ++ tickets ps (k+1) := by
  simp [tickets]

theorem reserves_cons (x : Int) (ps : Distribution) (k : Nat) :
    reserves (x :: ps) k =
      (if x = -1 then [k] else []) ++ reserves ps (k+1) := by
  by_cases e : x = -1 <;> simp [reserves,e]

theorem allocated (ok : Fits n ps) (k : Nat) :
    (tickets ps k).length + (reserves ps k).length = n := by
  induction ps generalizing n k with
  | nil => exact (show n = 0 from ok).symm
  | cons x xs ih =>
    rw [Fits] at ok
    have tail := ih ok.2.2.2 (k+1)
    rw [tickets_cons,reserves_cons,List.length_append,List.length_append,List.length_replicate]
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem symbol_count (ok : Fits n ps) (k s : Nat) :
    (tickets ps k).count s + (reserves ps k).count s =
      if s < k then 0 else massAt ps (s-k) := by
  induction ps generalizing n k with
  | nil => simp [tickets,reserves,massAt]
  | cons x xs ih =>
    rw [Fits] at ok
    rw [tickets_cons,reserves_cons,List.count_append,List.count_append,List.count_replicate]
    have tail := ih ok.2.2.2 (k+1)
    rcases Nat.lt_trichotomy s k with lt | eq | gt
    · rw [ite_eq_left lt]
      simp [show k ≠ s by omega, show s < k+1 by omega] at tail ⊢
      split <;> simp [show k ≠ s by omega] <;> omega
    · subst s
      simp [massAt] at tail ⊢
      split <;> simp <;> omega
    · have shift : s - k = s - (k+1) + 1 := by omega
      rw [ite_eq_right (show ¬s < k by omega), shift, massAt, List.getElem?_cons_succ]
      rw [ite_eq_right (by omega), massAt] at tail
      have ne : k ≠ s := by omega
      by_cases e : x = -1 <;> simp [ne,e] <;> exact tail

def topSlots (log k : Nat) :=
  (List.range k).map (fun i => 2^log - (i+1))

theorem top_distinct (le : n ≤ 2^log) : (topSlots log n).Nodup := by
  unfold topSlots List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j _ hj lt
  have := List.mem_range.mp hj
  omega

theorem top_mem (le : n ≤ 2^log) :
    s ∈ topSlots log n ↔ 2^log - n ≤ s ∧ s < 2^log := by
  simp only [topSlots,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,b,rfl⟩
    omega
  · rintro ⟨l,r⟩
    exact ⟨2^log - (s+1),by omega,by omega⟩

theorem placement_lists (valid : 4 ≤ log) (ok : Fits (2^log) ps) :
    (placements log ps).map Prod.fst = spread log (rare ps).length ++ topSlots log (rare ps).length ∧
    (placements log ps).map Prod.snd = regular ps ++ rare ps := by
  have n : (regular ps).length + (rare ps).length = 2^log := allocated ok 0
  have m := (spread_perm valid (rare ps).length).length_eq
  rw [List.length_range] at m
  have t : (topSlots log (rare ps).length).length = (rare ps).length := by simp [topSlots]
  change ((spread log (rare ps).length).zip (regular ps) ++
    (topSlots log (rare ps).length).zip (rare ps)).map _ = _ ∧
    ((spread log (rare ps).length).zip (regular ps) ++
    (topSlots log (rare ps).length).zip (rare ps)).map _ = _
  rw [List.map_append,List.map_append,List.map_fst_zip (by omega),
    List.map_fst_zip (by omega),List.map_snd_zip (by omega),List.map_snd_zip (by omega)]
  exact ⟨rfl,rfl⟩

theorem placement_perm (valid : 4 ≤ log) (ok : Fits (2^log) ps) :
    ((placements log ps).map Prod.fst).Perm (List.range (2^log)) := by
  rw [(placement_lists valid ok).1]
  have size : (regular ps).length + (rare ps).length = 2^log := allocated ok 0
  have bound : (rare ps).length ≤ 2^log := by omega
  have main := spread_perm valid (rare ps).length
  have top := top_distinct bound
  have distinct := main.nodup_iff.mpr List.nodup_range
  have disjoint : ∀ a ∈ spread log (rare ps).length,
      ∀ b ∈ topSlots log (rare ps).length, a ≠ b := by
    intro a ha b hb
    have := List.mem_range.mp (main.mem_iff.mp ha)
    have := (top_mem bound).mp hb
    omega
  rw [List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨distinct,top,disjoint⟩) List.nodup_range]
  intro i
  rw [List.mem_append,main.mem_iff,top_mem bound,List.mem_range,List.mem_range]
  omega

theorem symbols_perm (valid : 4 ≤ log) (ok : Fits (2^log) ps) :
    (symbols log ps).toList.Perm (regular ps ++ rare ps) := by
  let a := symbols log ps
  let f := fun (i : Nat) => a[i]?.getD 0
  have size : a.size = 2^log := by simp [a,symbols,scatter_size]
  have perm := placement_perm valid ok
  have all : (List.range (2^log)).map f = a.toList := by
    apply List.ext_getElem
    · simp [size]
    · intro i hi _
      have bound : i < a.size := by simpa [size] using hi
      simp [f, Array.getElem?_eq_getElem bound]
  have pairs : ((placements log ps).map Prod.fst).map f = (placements log ps).map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨i,s⟩ mem
    have loc := List.mem_range.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨(i,s),mem,rfl⟩))
    have e : a[i]? = some s := scatter_hit (perm.nodup_iff.mpr List.nodup_range) mem
      (by simpa using loc)
    simp [f,e]
  rw [← (placement_lists valid ok).2,← pairs]
  change a.toList.Perm _
  rw [← all]
  exact perm.symm.map f

theorem symbols_count (valid : 4 ≤ log) (ok : Fits (2^log) ps) (s : Nat) :
    (symbols log ps).toList.count s = massAt ps s := by
  rw [(symbols_perm valid ok).count_eq, List.count_append]
  simpa only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,tickets,reserves,regular,rare]
    using symbol_count ok 0 s

end RCompress.Zstd.FSE
