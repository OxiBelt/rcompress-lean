import RCompress.Algorithms.Waves.ProbeReduced

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {n : Nat} {x : Input n} {qs : List (Key n)}

def through (x : Input n) : List (Key n) → List (Key n)
  | [] => []
  | j::js => j :: (if x j then [] else through x js)

def rank (x : Input n) (qs : List (Key n)) := (through x qs).length

theorem extends_to (x : Input n) (qs : List (Key n)) :
    (through x qs).Sublist qs := by
  induction qs with
  | nil => exact .slnil
  | cons j js ih =>
    rw [through]
    apply List.Sublist.cons_cons
    split
    · exact List.nil_sublist _
    · exact ih

theorem bound (x : Input n) (qs : List (Key n)) : rank x qs ≤ qs.length :=
  (extends_to x qs).length_le

theorem first (j : Key n) (x : Input n) (qs : List (Key n)) :
    rank x (j::qs) = (if x j then 0 else rank x qs)+1 := by
  rw [rank,through,List.length_cons];split <;> rfl

theorem traced (off : x none = false) (positive : ∃ j ∈ qs, x j) :
    (Tree.scan qs).path x = through x qs ++ [none] := by
  induction qs with
  | nil => simp at positive
  | cons j js ih =>
    cases hit : x j
    · have tail : ∃ k ∈ js, x k := by
        obtain ⟨k,m,yes⟩ := positive
        rcases List.mem_cons.mp m with rfl|rest
        · simp [hit] at yes
        · exact ⟨k,rest,yes⟩
      rw [Tree.scan,Tree.path,hit,through,hit,List.cons_append]
      exact congrArg (j :: ·) (ih tail)
    · rw [Tree.reached x j js hit,through,off,hit]
      rfl

theorem exists_hit (all : All qs) (active : ¬Quiet x) : ∃ j ∈ qs, x j := by
  apply Classical.byContradiction
  intro none
  apply active
  intro i
  exact Bool.eq_false_iff.mpr (fun ok => none ⟨_,all i,ok⟩)

end RCompress.LZ.Wave.Joint.Probe.Normal
