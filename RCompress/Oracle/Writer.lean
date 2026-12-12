import RCompress.Pipeline.WriterFold

namespace RCompress.Wire.Grouping

def all (limit : Nat) (s : State) : List Nat → List State
  | [] => [s]
  | w::ws =>
    let hold := if s.used+w ≤ limit then all limit (s.keep w) ws else []
    let flush := if 8 ≤ s.used ∧ s.used%8+w ≤ limit then all limit (s.release w) ws else []
    hold ++ flush

theorem all_iff {limit : Nat} {s t : State} {ws : List Nat} :
    t ∈ all limit s ws ↔ Schedule limit s ws t := by
  constructor
  · intro h
    induction ws generalizing s with
    | nil =>
      obtain rfl := List.mem_singleton.mp h
      exact .nil
    | cons w ws ih =>
      rw [all] at h
      rcases List.mem_append.mp h with held | released
      · split at held
        next ok => exact .cons (.keep ok) (ih held)
        next => contradiction
      · split at released
        next ok => exact .cons (.release ok.1 ok.2) (ih released)
        next => contradiction
  · intro h
    induction h with
    | nil => exact List.mem_singleton_self _
    | cons move _ ih =>
      rw [all,List.mem_append]
      cases move with
      | keep ok => exact .inl (by rwa [ite_eq_left ok])
      | release low ok => exact .inr (by rwa [ite_eq_left ⟨low,ok⟩])

/-- Alternative grouping policy. Reserve seven bits at every group
    boundary even when the true incoming phase is smaller. Avoid
    issuing an empty drain when fewer than eight bits are pending. -/
structure Conservative where
  state : State := {}
  since : Nat := 0
  deriving Repr, DecidableEq

def Conservative.Valid (x : Conservative) :=
  x.since ≤ x.state.used ∧ x.state.used ≤ x.since+7

def reserve (limit : Nat) (x : Conservative) (w : Nat) : Conservative :=
  if x.since+w+7 ≤ limit ∨ x.state.used < 8 then ⟨x.state.keep w,x.since+w⟩
  else ⟨x.state.release w,w⟩

theorem conservative_step {limit : Nat} {x : Conservative} {w : Nat}
    (safe : x.Valid) (small : w+7 ≤ limit) :
    (reserve limit x w).Valid ∧ Move limit x.state w (reserve limit x w).state := by
  unfold Conservative.Valid at *
  rw [reserve]
  split
  · exact ⟨by simp only [State.keep];omega,.keep (by omega)⟩
  · exact ⟨by simp only [State.release];omega,.release (by omega) (by omega)⟩

theorem conservative_legal {limit : Nat} {x : Conservative} {ws : List Nat}
    (safe : x.Valid) (fits : ∀ w ∈ ws, w+7 ≤ limit) :
    Schedule limit x.state ws (ws.foldl (reserve limit) x).state := by
  induction ws generalizing x with
  | nil => exact .nil
  | cons w ws ih =>
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp fits
    obtain ⟨ok,action⟩ := conservative_step safe small
    exact .cons action (ih ok rest)

theorem no_more {limit : Nat} {ws : List Nat} (fits : ∀ w ∈ ws, w+7 ≤ limit) :
    (plan limit {} ws).total ≤ (ws.foldl (reserve limit) {}).state.total :=
  (optimal (conservative_legal (x := {}) (by simp [Conservative.Valid]) fits)).2.1

theorem strict_example :
    (plan 64 {} [8,8,8,8,8,8,8,8]).total = 1 ∧
    ([8,8,8,8,8,8,8,8].foldl (reserve 64) {}).state.total = 2 := by decide +kernel

end RCompress.Wire.Grouping
