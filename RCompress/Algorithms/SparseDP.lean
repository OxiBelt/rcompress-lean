import RCompress.Algorithms.SparseKey

namespace RCompress.Zstd.FSE.Sparse

def candidates (d : Nat) (e : Demand) (row : List Label) :=
  (row.flatMap fun a => (choices d e).map (extend d e a)).filter (·.total ≤ 2^d)

def solve (precise : Bool) (d : Nat) : List Demand → List Label
  | [] => [assess d [] []]
  | e::ev => Buckets.compact (policy precise d) (candidates d e (solve precise d ev))

def Good (d : Nat) (ev : List Demand) (a : Label) :=
  ∃ ks, Admissible d ev ks ∧ a = assess d ev ks ∧ a.total ≤ 2^d

variable {d : Nat} {ev : List Demand} {e : Demand} {precise : Bool} {a : Label}
  {ks : List Nat}

theorem Good.run (h : Good d ev a) : a.run < 4 := by
  obtain ⟨_,_,rfl,_⟩ := h
  exact fits _

theorem Good.total (h : Good d ev a) : a.total ≤ 2^d := by
  obtain ⟨_,_,_,ok⟩ := h;exact ok

theorem step_valid (prior : ∀ r ∈ solve precise d ev, Good d ev r)
    (mem : a ∈ candidates d e (solve precise d ev)) : Good d (e::ev) a := by
  obtain ⟨seen,safe⟩ := List.mem_filter.mp mem
  obtain ⟨r,earlier,choice⟩ := List.mem_flatMap.mp seen
  obtain ⟨ks,valid,rfl,_⟩ := prior r earlier
  obtain ⟨k,allowed,rfl⟩ := List.mem_map.mp choice
  obtain ⟨more,legal,eq⟩ := advance_ok valid allowed
  exact ⟨more,legal,eq,of_decide_eq_true safe⟩

theorem valid (mem : a ∈ solve precise d ev) : Good d ev a := by
  induction ev generalizing a with
  | nil =>
    have eq : a = assess d [] [] := by simpa [solve] using mem
    exact ⟨_,.empty,eq,by rw [eq];exact Nat.zero_le _⟩
  | cons e ev ih =>
    rw [solve] at mem
    exact step_valid (fun _ => ih) (Buckets.subset _ _ mem)

theorem complete (precise : Bool) (ok : Admissible d ev ks) (safe : mass d ks ≤ 2^d) :
    ∃ a ∈ solve precise d ev, Beats precise a (assess d ev ks) := by
  induction ev generalizing ks with
  | nil =>
    cases ok
    exact ⟨_,by rw [solve];exact List.mem_cons_self,Beats.refl ..⟩
  | cons e ev ih =>
    obtain ⟨tail,k,legal,choice,le,eq⟩ := origin ok
    obtain ⟨a,mem,h⟩ := ih legal (Nat.le_trans le safe)
    have next := h.step d e k
    rw [eq] at next
    have room : (extend d e a k).total ≤ 2^d :=
      Nat.le_trans (Nat.le_of_eq next.1) safe
    have seen : extend d e a k ∈ candidates d e (solve precise d ev) :=
      List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr ⟨k,choice,rfl⟩⟩,
        decide_eq_true room⟩
    have step := step_valid (fun _ => valid) seen
    obtain ⟨rep,found,dom⟩ := Buckets.covers (policy precise d) seen (inside precise room step.run)
    have restored : rep ∈ solve precise d (e::ev) := by rw [solve];exact found
    exact ⟨rep,restored,(reduce (valid restored).run step.run dom).trans next⟩

def filled (precise : Bool) (d : Nat) (ev : List Demand) :=
  (solve precise d ev).filter (·.total == 2^d)

def train (precise : Bool) (d : Nat) (ev : List Demand) :=
  (filled precise d ev).minOn? (Label.price d)

theorem train_sound (hit : train precise d ev = some a) :
    Feasible d ev a.tags ∧ a = assess d ev a.tags := by
  have mem : a ∈ filled precise d ev := by
    by_cases nil : filled precise d ev = []
    · simp [train,nil] at hit
    rw [train,List.minOn?_eq_some_minOn nil] at hit
    cases hit;exact List.minOn_mem
  obtain ⟨seen,amount⟩ := List.mem_filter.mp mem
  obtain ⟨_,ok,rfl,_⟩ := valid seen
  exact ⟨⟨ok,beq_iff_eq.mp amount⟩,rfl⟩

theorem train_optimum (precise : Bool) (ok : Feasible d ev ks) :
    ∃ a, train precise d ev = some a ∧
      a.price d ≤ bytes d ev ks + if precise then 0 else 1 := by
  obtain ⟨a,mem,le⟩ := complete precise ok.1 (Nat.le_of_eq ok.2)
  have full : a.total = 2^d := le.1.trans ok.2
  have seen : a ∈ filled precise d ev := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr full⟩
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem seen),
    Nat.le_trans (List.apply_minOn_le_of_mem seen) (le.bytes d)⟩

end RCompress.Zstd.FSE.Sparse
