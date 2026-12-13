import RCompress.Cost.MassScreen
import RCompress.Algorithms.PhaseArray

namespace RCompress.Zstd.FSE.Sparse.Frontier

def eligible (d r u : Nat) (e : Demand) (row : List Label) :=
  (candidates d e row).filter (fun a => decide (viable d r u a.total))

/-- r counts unassigned positions to the left of this suffix.
    u counts required positions among them. -/
def search (d r u : Nat) : List Demand → List Label
  | [] => [assess d [] []]
  | e::ev => compact d (eligible d r u e (search d (r+1) (u+e.required.toNat) ev))

def answer (d : Nat) (ev : List Demand) :=
  ((search d 0 0 ev).filter (·.total == 2^d)).minOn? (Label.price d)

variable {d r u : Nat} {e : Demand} {ev : List Demand} {a : Label} {ks : List Nat}
  {row : List Label}

theorem advance_good (prior : ∀ x ∈ row, Good d ev x)
    (mem : a ∈ eligible d r u e row) : Good d (e::ev) a := by
  obtain ⟨seen,safe⟩ := List.mem_filter.mp (List.mem_filter.mp mem).1
  obtain ⟨x,earlier,choice⟩ := List.mem_flatMap.mp seen
  obtain ⟨ks,ok,rfl,_⟩ := prior x earlier
  obtain ⟨k,allowed,rfl⟩ := List.mem_map.mp choice
  obtain ⟨more,legal,eq⟩ := advance_ok ok allowed
  exact ⟨_,legal,eq,of_decide_eq_true safe⟩

theorem sound (hit : a ∈ search d r u ev) : Good d ev a := by
  induction ev generalizing a r u with
  | nil =>
    have eq : a = assess d [] [] := by simpa [search] using hit
    exact ⟨_,.empty,eq,by rw [eq];exact Nat.zero_le _⟩
  | cons e ev ih =>
    rw [search] at hit
    exact advance_good (fun _ => ih) (subset _ _ hit)

theorem capacityAll (d r u : Nat) (ev : List Demand) :
    (search d r u ev).length ≤ 4*(2^d+1)*8 := by
  cases ev with
  | nil =>
    rw [search,List.length_singleton]
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.zero_lt_succ (2^d))) (by decide)
  | cons =>
    rw [search]
    exact bound _ (fun _ m => (advance_good (fun _ => sound) m).run)

theorem represents (ok : Admissible d ev ks) (safe : viable d r u (mass d ks)) :
    ∃ a ∈ search d r u ev, Dominates a (assess d ev ks) := by
  induction ev generalizing ks r u with
  | nil =>
    cases ok
    exact ⟨_,by rw [search];exact List.mem_cons_self,Dominates.refl _⟩
  | cons e ev ih =>
    obtain ⟨tail,k,legal,choice,_,eq⟩ := origin ok
    have before := earlier (x := assess d ev tail) (r := r) (u := u) choice (by rw [eq];exact safe)
    obtain ⟨x,mem,h⟩ := ih legal before
    have next := h.step d e k
    rw [eq] at next
    have room : viable d r u (extend d e x k).total := by rw [next.1];exact safe
    have seen : extend d e x k ∈ eligible d r u e (search d (r+1) (u+e.required.toNat) ev) :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,mem,
        List.mem_map.mpr ⟨k,choice,rfl⟩⟩,decide_eq_true room.1⟩,decide_eq_true room⟩
    have step := advance_good (fun _ => sound) seen
    obtain ⟨rep,found,dom⟩ := covers seen room.1 step.run
    rw [search]
    exact ⟨_,found,dom.trans next⟩

theorem feasible (hit : answer d ev = some a) :
    Feasible d ev a.tags ∧ a = assess d ev a.tags := by
  let options := (search d 0 0 ev).filter (·.total == 2^d)
  have mem : a ∈ options := by
    change options.minOn? (Label.price d) = some a at hit
    by_cases nil : options = []
    · simp [nil] at hit
    rw [List.minOn?_eq_some_minOn nil] at hit
    cases hit;exact List.minOn_mem
  obtain ⟨seen,amount⟩ := List.mem_filter.mp mem
  obtain ⟨_,ok,rfl,_⟩ := sound seen
  exact ⟨⟨ok,beq_iff_eq.mp amount⟩,rfl⟩

theorem optimal (ok : Feasible d ev ks) :
    ∃ a, answer d ev = some a ∧ a.price d ≤ bytes d ev ks := by
  have enough : viable d 0 0 (mass d ks) := by rw [ok.2];exact full d
  obtain ⟨a,mem,le⟩ := represents ok.1 enough
  have seen : a ∈ (search d 0 0 ev).filter (·.total == 2^d) :=
    List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr (le.1.trans ok.2)⟩
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem seen),
    Nat.le_trans (List.apply_minOn_le_of_mem seen) (le.price d)⟩

end RCompress.Zstd.FSE.Sparse.Frontier
