import RCompress.Core.StageDrive

namespace RCompress.Wire.Script

variable {ι α : Type} {R : ι → Type} {i : ι} {n k : Nat}
  {s : Script R α} {g h : Grammar α}

theorem Models.congr (ok : Models n k s g) (eq : ∀ bs, g.run bs = h.run bs) :
    Models n k s h := ⟨ok.safe,fun bs => (ok.exact bs).trans (eq bs)⟩

def repeated (s : Script R α) (rev : List α) : Nat → Script R (List α)
  | 0 => .done rev.reverse
  | k+1 => do
    let v ← s
    repeated s (v::rev) k

def prepend (rev : List α) (g : Grammar (List α)) : Grammar (List α) := do
  let xs ← g
  return rev.reverse ++ xs

theorem Models.repeated_ok (ok : Models n k s g) (count : Nat) (rev : List α) :
    Models n (k*count) (repeated s rev count) (prepend rev (Grammar.many g count)) := by
  induction count generalizing rev with
  | zero =>
    refine ⟨trivial,fun bs => ?_⟩
    change some (rev.reverse,bs) = some (rev.reverse++[],bs)
    rw [List.append_nil]
  | succ count ih =>
    rw [repeated,Nat.mul_succ]
    apply (ok.bind (f := fun x => repeated s (x::rev) count)
      (h := fun x => prepend (x::rev) (Grammar.many g count)) (fun x _ _ => ih (x::rev))).congr
    intro bits
    simp only [prepend,Grammar.many,Grammar.run_bind,Option.bind_assoc,
      List.reverse_cons,List.append_assoc,List.singleton_append,Grammar.run_pure]
    rfl

theorem Models.many (ok : Models n k s g) (count : Nat) :
    Models n (k*count) (repeated s [] count) (Grammar.many g count) := by
  apply (ok.repeated_ok count []).congr
  intro bs
  simp only [prepend,Grammar.run_bind,List.reverse_nil,List.nil_append,Grammar.run_pure]
  cases (Grammar.many g count).run bs with
  | some p => cases p;rfl
  | none => rfl

def checked (g : Grammar α) (test : α → Bool) : Grammar α := do
  let a ← g
  if test a then pure a else Grammar.reject

theorem checked_run (g : Grammar α) (test : α → Bool) (bs : Bits) :
    (checked g test).run bs = (g.run bs).bind (fun (a,r) => if test a then some (a,r) else none) := by
  rw [checked,Grammar.run_bind]
  cases g.run bs with
  | none => rfl
  | some pair => obtain ⟨x,_⟩ := pair;dsimp only [Option.bind_some];split <;> rfl

theorem distribute (g : Grammar α) (test : α → Bool) (count : Nat) (bs : Bits) :
    (Grammar.many (checked g test) count).run bs =
      (checked (Grammar.many g count) (fun xs => xs.all test)).run bs := by
  induction count generalizing bs with
  | zero => rfl
  | succ count ih =>
    rw [Grammar.many,Grammar.run_bind,checked_run,checked_run,Grammar.many,Grammar.run_bind]
    cases found : g.run bs with
    | none => rfl
    | some pair =>
      obtain ⟨x,r⟩ := pair
      simp only [Option.bind_some,Grammar.run_bind,Grammar.run_pure]
      cases tag : test x
      · simp only [Bool.false_eq_true,↓reduceIte,Option.bind_none]
        cases (Grammar.many g count).run r with
        | none => rfl
        | some p => cases p;simp [tag]
      · simp only [↓reduceIte,Option.bind_some,ih,checked_run]
        cases (Grammar.many g count).run r with
        | none => rfl
        | some pair => cases pair;simp [tag];split <;> rfl

end RCompress.Wire.Script
