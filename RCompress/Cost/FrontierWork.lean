import RCompress.Algorithms.FastPhase

namespace RCompress.Zstd.FSE.Sparse.Frontier

variable {d r u : Nat} {xs : List Label} {ev : List Demand}

theorem address_eq {x : Label} {i : Nat} (hi : i < (index d xs).toList.length)
    (mem : x ∈ (index d xs).toList[i]) : address x = i := by
  have inRange := hi
  rw [Array.length_toList,length] at inRange
  have found := lookup inRange xs
  rw [← Array.getElem?_toList,List.getElem?_eq_getElem hi] at found
  rw [Option.some.inj found] at mem
  exact beq_iff_eq.mp (List.mem_filter.mp ((collected _).2.1 mem)).2

theorem separated (d : Nat) (xs : List Label) : Free (compact d xs) := by
  rw [Free,compact,List.pairwise_flatten]
  constructor
  · intro ys m
    obtain ⟨_,rfl⟩ := line m
    exact (collected _).1
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt a ha b hb
    have left := address_eq hi ha
    have right := address_eq hj hb
    have diff : address a ≠ address b := by omega
    unfold address at diff
    constructor
    · exact fun m => diff (by rw [m.1,m.2.1])
    · exact fun m => diff (by rw [m.1,m.2.1])

theorem unique (d r u : Nat) (ev : List Demand) :
    ((search d r u ev).map (key true)).Nodup := by
  have h : Free (search d r u ev) := by
    cases ev with
    | nil => simp [search,Free]
    | cons => exact separated ..
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ h
  intro a b ma mb both eq
  have x := (sound ma).run
  have y := (sound mb).run
  change key true a = key true b at eq
  simp [key,stride] at eq
  exact (comparable (a := a) (b := b) (by omega) (by omega) (by omega)).elim both.1 both.2

/-- A pointwise bound on every suffix, even when the old frontier never
    approached its capacity. -/
theorem rows (d r u : Nat) (ev : List Demand) :
    (search d r u ev).length ≤ (solve true d ev).length := by
  have sub : (search d r u ev).map (key true) ⊆ (solve true d ev).map (key true) := by
    intro i m
    obtain ⟨a,seen,rfl⟩ := List.mem_map.mp m
    obtain ⟨ks,ok,rfl,cap⟩ := sound seen
    obtain ⟨q,hit,le⟩ := Sparse.complete true ok cap
    refine List.mem_map.mpr ⟨q,hit,?_⟩
    simp only [key,stride,↓reduceIte,le.1,le.2.1,le.2.2.1 rfl]
  simpa using (unique d r u ev).length_le_of_subset sub

def work (d r u : Nat) : List Demand → Nat
  | [] => 0
  | e::es =>
    let need := u+e.required.toNat
    work d (r+1) need es + (search d (r+1) need es).length*(choices d e).length

theorem noMore (d r u : Nat) (ev : List Demand) :
    work d r u ev ≤ attempts true d ev := by
  induction ev generalizing r u with
  | nil => exact Nat.le_refl _
  | cons e ev ih =>
    rw [work,attempts]
    exact Nat.add_le_add (ih _ _) (Nat.mul_le_mul_right _ (rows ..))

end RCompress.Zstd.FSE.Sparse.Frontier
