import RCompress.Formats.Brotli.Resume.Read

namespace RCompress.Brotli.Resume
open Wire

structure Cursor where
  stage : Stage
  suffix : Bits := []

def moves (s t : Stage) (bs rest : Bits) :=
  if s.produced < t.produced then true
  else if t.rank < s.rank then true
  else decide (rest.length < bs.length)

variable {s t : Stage} {bs rest a : Bits} {k pos : Nat}

theorem moves_iff : moves s t bs rest = true ↔
    s.produced < t.produced ∨ t.rank < s.rank ∨ rest.length < bs.length := by
  unfold moves
  split <;> simp_all <;> grind

theorem self (step : Step pos s t a) (stuck : moves s t (a ++ rest) rest ≠ true) :
    s = t ∧ a = [] := by
  have bad := mt moves_iff.mpr stuck
  rw [List.length_append] at bad
  have emp : a = [] := List.length_eq_zero_iff.mp (by omega)
  subst a
  exact ⟨step.stuck (by omega) (by omega),rfl⟩

theorem shorter (got : read s bs = some (t,rest)) (budget : t.demand ≤ k)
    (progress : moves s t bs rest = true) :
    Prod.Lex (· < ·) (· < ·) (k-t.produced+rest.length,t.rank) (k-s.produced+bs.length,s.rank) := by
  have align : (8-bs.length%8 + bs.length)%8 = 0 := by omega
  obtain ⟨a,step,rfl⟩ := (read_iff align).mp got
  have more := moves_iff.mp progress
  rw [List.length_append] at more ⊢
  have := step.grows
  have := t.le
  by_cases h : k-t.produced+rest.length < k-s.produced+(a.length+rest.length)
  · exact Prod.Lex.left _ _ h
  · rw [show k-t.produced+rest.length = k-s.produced+(a.length+rest.length) by omega]
    exact Prod.Lex.right _ (by omega)

/-- No rollback of a completed transition. A nondecodable suffix,
    budget failure or silent self loop leaves the last checkpoint. -/
def pump (k : Nat) (s : Stage) (bs : Bits) : Cursor :=
  match _got : read s bs with
  | none => ⟨s,bs⟩
  | some (t,r) =>
    if t.demand ≤ k ∧ moves s t bs r then pump k t r else ⟨s,bs⟩
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by
  rename_i h
  exact shorter _got h.1 h.2

def Cursor.feed (old : Cursor) (limit : Nat) (input : Bytes) : Cursor :=
  pump limit old.stage (old.suffix ++ unpack input)

def start (ctx : ContextTables) (src : Sources) (extended : Bool) : Cursor :=
  ⟨.start ctx src extended,[]⟩

theorem pump_none (none : read s bs = Option.none) : pump k s bs = ⟨s,bs⟩ := by
  rw [pump]
  split
  · rfl
  next hit => rw [none] at hit;contradiction

theorem pump_step (hit : read s bs = some (t,rest)) :
    pump k s bs = if t.demand ≤ k ∧ moves s t bs rest then pump k t rest else ⟨s,bs⟩ := by
  rw [pump]
  split
  next no => rw [hit] at no;contradiction
  next got =>
    rw [hit] at got
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
    rfl

theorem pump_more (hit : read s bs = some (t,rest)) (ok : t.demand ≤ k)
    (progress : moves s t bs rest = true) : pump k s bs = pump k t rest := by
  rw [pump_step hit,ite_eq_left ⟨ok,progress⟩]

theorem pump_safe (k : Nat) (s : Stage) (bs : Bits) (ok : s.demand ≤ k) :
    (pump k s bs).stage.demand ≤ k ∧ s.produced ≤ (pump k s bs).stage.produced ∧
      (pump k s bs).suffix.length ≤ bs.length := by
  cases hit : read s bs with
  | none => rw [pump_none hit];exact ⟨ok,Nat.le_refl _,Nat.le_refl _⟩
  | some p =>
    obtain ⟨t,r⟩ := p
    rw [pump_step hit]
    split
    next gate =>
      obtain ⟨bound,more,short⟩ := pump_safe k t r gate.1
      obtain ⟨a,step,rfl⟩ := (read_iff (by omega : (8-bs.length%8+bs.length)%8=0)).mp hit
      exact ⟨bound,Nat.le_trans step.grows more,by simp;omega⟩
    next => exact ⟨ok,Nat.le_refl _,Nat.le_refl _⟩
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by apply shorter hit <;> solve_by_elim [And.left,And.right]

end RCompress.Brotli.Resume
