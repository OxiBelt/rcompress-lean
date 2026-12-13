import RCompress.Algorithms.Demand.ForwardRoute

namespace RCompress.LZ.Demand

def fetches (cap : Nat) (qs : List Query) := (qs.flatMap (Query.needs · cap)).length

def remaining (cap : Nat) (q : Query) :=
  (q.needs cap).erase (source q.base q.token)

def perGroup (cap : Nat) (qs : List Query) :=
  (if qs.isEmpty then 0 else 1) + (qs.reverse.flatMap (remaining cap)).length

def expense (cap : Nat) (groups : List (List Query)) := (groups.map (perGroup cap)).sum

theorem source_mem (q : Query) (cap : Nat) : source q.base q.token ∈ q.needs cap := by
  unfold source Query.needs
  cases q.token
  · simp
  · simp only;split <;> simp

theorem accounting (qs : List Query) (cap : Nat) :
    (qs.reverse.flatMap (remaining cap)).length + qs.length = fetches cap qs := by
  rw [List.length_flatMap,List.map_reverse,List.sum_reverse,fetches,List.length_flatMap]
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have pos := List.length_pos_of_mem (source_mem q cap)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [remaining,List.length_erase_of_mem (source_mem q cap)]
    omega

theorem visits {gs : List (List Query)} (active : ∀ l ∈ gs, l ≠ []) (cap : Nat) :
    expense cap gs + gs.flatten.length = fetches cap gs.flatten + gs.length := by
  induction gs with
  | nil => simp [expense,fetches]
  | cons g gs ih =>
    have prior := ih fun i h => active i (List.mem_cons_of_mem _ h)
    have nonempty := active g List.mem_cons_self
    have localCost := accounting g cap
    rw [expense,List.map_cons,List.sum_cons,perGroup,ite_eq_right (by simpa using nonempty),
      List.flatten_cons,List.length_append,fetches,List.flatMap_append,List.length_append,List.length_cons]
    unfold expense fetches at prior
    unfold fetches at localCost
    omega

variable {p : Limits} {h x : Bytes} {ts : List Token}

theorem active (valid : Expands p h ts x) (cap : Nat) :
    ∀ l ∈ (stages cap h.length ts (last (h.length+x.length))).groups, l ≠ [] := by
  induction valid with
  | nil => simp [stages,group,tag]
  | @cons h t ts a x step rest ih =>
    rw [List.length_append,← Nat.add_assoc,← List.length_append,stages_cons,
      ← step.size,← List.length_append]
    intro l mem
    rcases List.mem_cons.mp mem with rfl|member
    · have spec := exact rest cap (roots := last ((h++a).length+x.length))
        (fun _ hit => Nat.le_of_eq (last_iff.mp hit))
      have seed := (floor rest spec (last_iff.mpr rfl)).1
      have lo : h.length < (h++a).length := by rw [List.length_append];have := step.positive;omega
      have positive := List.length_pos_of_mem ((partition h.length _ _).2.mpr ⟨seed,lo⟩)
      apply List.ne_nil_of_length_pos
      simpa only [advance,List.append_nil,List.length_map,stage_need]
    · exact ih _ member

theorem saved (valid : Expands p h ts x) (cap : Nat) :
    let roots := last (h.length+x.length)
    let paid := expense cap (stages cap h.length ts roots).groups
    let work := (solve cap h.length ts roots).plan
    paid + work.length = fetches cap work + ts.length := by
  have eq := visits (active valid cap) cap
  have e := congrArg Script.plan (flat cap h.length ts (last (h.length+x.length)))
  rw [stage_count] at eq
  simp only [Batches.flat] at e
  rw [e] at eq
  exact eq

end RCompress.LZ.Demand
