import RCompress.Algorithms.Waves.ProbeCube

namespace RCompress.LZ.Wave.Joint.Probe.Oracle
variable {n : Nat} {t : Tree n} {xs : List (Input n)}
  {ks : List (Key n)} {fuel : Nat}

def Fixed (ks : List (Key n)) (xs : List (Input n)) :=
  ∀ i, i ∉ ks → ∀ x ∈ xs, ∀ y ∈ xs, x i = y i

def Covers (menu : List (Tree n)) (t : Tree n) (xs : List (Input n)) :=
  ∃ u ∈ menu, ∀ x ∈ xs, u.path x ⊆ t.path x

theorem leaf (yes : same xs) : Covers (trees fuel ks xs) t xs := by
  have mem : Tree.done (output (sample xs)) ∈ trees fuel ks xs := by
    cases fuel <;> rw [trees,ite_eq_left yes] <;> exact List.mem_singleton_self _
  exact ⟨_,mem,fun _ _ => List.nil_subset _⟩

theorem sample_mem (ok : ¬same xs) : sample xs ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons => exact List.mem_cons_self

theorem Fixed.step (fixed : Fixed ks xs) (j : Key n) (bit : Bool) :
    Fixed (ks.erase j) (branch xs j bit) := by
  intro i no x one y two
  obtain ⟨a,b⟩ := List.mem_filter.mp one
  obtain ⟨c,d⟩ := List.mem_filter.mp two
  by_cases eq : i = j
  · subst i
    exact (beq_iff_eq.mp b).trans (beq_iff_eq.mp d).symm
  · exact fixed i (fun hit => no ((List.mem_erase_of_ne eq).mpr hit)) x a y c

theorem separate (fixed : Fixed ks xs) (room : ks.length ≤ fuel) (ok : Correct t xs) :
    Covers (trees fuel ks xs) t xs := by
  induction t generalizing fuel ks xs with
  | done v =>
    apply leaf
    by_cases yes : same xs
    · exact yes
    · apply constant.mpr
      intro x hit
      exact (ok _ (sample_mem yes)).symm.trans (ok _ hit)
  | ask j f ih =>
    by_cases yes : same xs
    · exact leaf yes
    by_cases seen : j ∈ ks
    · cases fuel with
      | zero =>
        have pos := List.length_pos_of_mem seen
        omega
      | succ n =>
        have len : (ks.erase j).length ≤ n := by rw [List.length_erase_of_mem seen];omega
        have part (b : Bool) : Correct (f b) (branch xs j b) := by
          intro x hit
          have ⟨old,choose⟩ := List.mem_filter.mp hit
          have orig := ok _ old
          rwa [Tree.run,beq_iff_eq.mp choose] at orig
        obtain ⟨l,ml,cl⟩ := ih false (fixed.step j false) len (part false)
        obtain ⟨r,mr,cr⟩ := ih true (fixed.step j true) len (part true)
        refine ⟨join j l r,?_,?_⟩
        · rw [trees,ite_eq_right yes]
          exact List.mem_flatMap.mpr ⟨j,seen,List.mem_flatMap.mpr ⟨l,ml,
            List.mem_map.mpr ⟨r,mr,rfl⟩⟩⟩
        · intro x hit i mem
          rw [join,Tree.path] at mem
          rw [Tree.path]
          rcases List.mem_cons.mp mem with rfl|tail
          · exact List.mem_cons_self
          · apply List.mem_cons_of_mem
            cases h : x j
            · rw [h] at tail
              exact cl x (List.mem_filter.mpr ⟨hit,by simp [h]⟩) tail
            · rw [h] at tail
              exact cr x (List.mem_filter.mpr ⟨hit,by simp [h]⟩) tail
    · let b := sample xs j
      have eq : ∀ x ∈ xs, x j = b := fun x hit => fixed j seen x hit _ (sample_mem yes)
      have right : Correct (f b) xs := by
        intro x hit
        have orig := ok _ hit
        rwa [Tree.run,eq x hit] at orig
      obtain ⟨a,ha,cover⟩ := ih b fixed room right
      refine ⟨a,ha,?_⟩
      intro x hit i mem
      rw [Tree.path,eq x hit]
      exact List.mem_cons_of_mem _ (cover _ hit mem)

theorem complete (ok : t.Exact) :
    ∃ u ∈ library n, ∀ x, u.path x ⊆ t.path x := by
  have fixed : Fixed (keys n) (all n) := fun j off => (off (key j)).elim
  have size : (keys n).length ≤ n+1 := by simp [keys,edges]
  obtain ⟨u,hit,each⟩ := separate fixed size (t := t) (fun x _ => ok x)
  exact ⟨_,hit,fun x => each x (full x)⟩

end RCompress.LZ.Wave.Joint.Probe.Oracle
