import RCompress.Formats.Brotli.Resume.Finish

namespace RCompress.Brotli.Resume

open Wire

/-- A restriction on an otherwise standard transition. It can
    observe states but cannot change output, consumption or budgets. -/
structure Profile where
  permits : Stage → Stage → Prop
  next : Stage → Bits → Option (Stage × Bits)
  agrees : ∀ {s t bs rest}, next s bs = some (t,rest) ↔
    read s bs = some (t,rest) ∧ permits s t

namespace Profile

inductive Path (p : Profile) : Nat → Stage → History → Bits → Prop where
  | stop {pos h} : Path p pos (.done h) h []
  | move {pos s t a h b} : Step pos s t a → p.permits s t →
      Path p (pos+a.length) t h b → Path p pos s h (a ++ b)

variable {p : Profile} {pos k : Nat} {s t : Stage} {bs rest a extra : Bits} {h : History}

theorem Path.full (path : p.Path pos s h bs) : Run pos s h bs := by
  induction path with
  | stop => exact .stop
  | move step _ _ ih => exact .next step ih

def visit (p : Profile) (k : Nat) (s : Stage) (bs : Bits) : Cursor :=
  match _got : p.next s bs with
  | none => ⟨s,bs⟩
  | some (u,tail) =>
    if u.demand ≤ k ∧ moves s u bs tail then p.visit k u tail else ⟨s,bs⟩
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by
  rename_i gate
  exact shorter (p.agrees.mp _got).1 gate.1 gate.2

theorem pause (no : p.next s bs = none) : p.visit k s bs = ⟨s,bs⟩ := by
  rw [visit]
  split
  · rfl
  next hit => rw [no] at hit;contradiction

theorem advance (hit : p.next s bs = some (t,rest)) :
    p.visit k s bs = if t.demand ≤ k ∧ moves s t bs rest then p.visit k t rest else ⟨s,bs⟩ := by
  rw [visit]
  split
  next no => rw [hit] at no;contradiction
  next got =>
    rw [hit] at got
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
    rfl

theorem success {s : Stage} {bs : Bits} {pos : Nat} (safe : s.demand ≤ k) (boundary : (pos+bs.length)%8 = 0)
    (seen : p.visit k s bs = ⟨.done h,rest⟩) :
    h.bytes.size ≤ k ∧ ∃ front, p.Path pos s h front ∧ bs = front ++ rest := by
  cases hit : p.next s bs with
  | none =>
    rw [pause hit] at seen
    cases seen
    exact ⟨safe,_,.stop,rfl⟩
  | some pair =>
    obtain ⟨t,r⟩ := pair
    rw [advance hit] at seen
    split at seen
    next gate =>
      obtain ⟨got,allowed⟩ := p.agrees.mp hit
      obtain ⟨a,step,eq⟩ := (read_iff boundary).mp got
      have ready : (pos+a.length+r.length)%8 = 0 := by rw [eq,List.length_append] at boundary;omega
      obtain ⟨limit,b,path,tail⟩ := success gate.1 ready seen
      exact ⟨limit,_,.move step allowed path,by rw [eq,tail,List.append_assoc]⟩
    next =>
      cases seen
      exact ⟨safe,_,.stop,rfl⟩
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by apply shorter (p.agrees.mp hit).1 <;> solve_by_elim [And.left,And.right]

theorem Path.complete (path : p.Path pos s h bs) (budget : h.bytes.size ≤ k) (r : Bits)
    (align : (pos+(bs ++ r).length)%8 = 0) : p.visit k s (bs ++ r) = ⟨.done h,r⟩ := by
  induction path with
  | @stop _ h =>
    have no : p.next (.done h) r = none := by
      cases hit : p.next (.done h) r with
      | none => rfl
      | some x =>
        obtain ⟨a,b⟩ := x
        have impossible := (p.agrees.mp hit).1
        contradiction
    exact pause no
  | @move pos s t a out b first allowed later ih =>
    have tail : (pos+a.length+(b ++ r).length)%8 = 0 := by
      rw [List.append_assoc,List.length_append,← Nat.add_assoc] at align
      exact align
    rw [List.append_assoc] at align ⊢
    by_cases progress : moves s t (a ++ (b ++ r)) (b ++ r) = true
    · have read := (read_iff align).mpr ⟨_,first,rfl⟩
      rw [advance (p.agrees.mpr ⟨read,allowed⟩),ite_eq_left ⟨Nat.le_trans later.full.bound budget,progress⟩]
      exact ih budget tail
    · obtain ⟨rfl,rfl⟩ := self first progress
      exact ih budget tail

end Profile
end RCompress.Brotli.Resume
