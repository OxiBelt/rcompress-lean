import RCompress.Formats.Brotli.Staged.TightLengths

namespace RCompress.Brotli.Staged.Fine
open Wire Run Script

def width := 24

def pair (c : Code) : Grammar (Nat × Nat) := do
  let sym ← c.symbol
  if 17 < sym then Grammar.reject else
    let x ← Grammar.field (if sym = 16 then 2 else if sym = 17 then 3 else 0)
    return (sym,x)

def operation (c : Code) (r : Repetition) : Plan Extension := do
  let (sym,x) ← ask .run (pair c)
  return extend r sym x

variable {c : Code} {r : Repetition} {s n : Nat}

theorem pairOK (short : Limit.Short c 5) :
    Models width 1 (ask .run (pair c)) (pair c) := by
  apply read_ok
  intro result xs accepted
  have hit := Grammar.run_append _ accepted []
  rw [List.append_nil,pair,Grammar.run_bind] at hit
  obtain ⟨⟨sym,_⟩,tag,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,rfl⟩ := Code.exact.mp tag
  have := short sym
  dsimp only at more;split at more
  · contradiction
  rw [Grammar.run_bind] at more
  obtain ⟨⟨_,_⟩,x,last⟩ := Option.bind_eq_some_iff.mp more
  have := (Limit.field x).2
  cases last
  rw [List.length_append];unfold width
  have extra : (if sym = 16 then 2 else if sym = 17 then 3 else 0) ≤ 3 := by
    split <;> first | omega | split <;> omega
  simp only [List.length_nil] at *;omega

theorem operationOK (short : Limit.Short c 5) :
    Models width 1 (operation c r) (readExtension c r) := by
  let f := fun z : Nat × Nat => extend r z.1 z.2
  have valid := (pairOK short).bind (m := 0) (f := fun x => pure (f x))
    (h := fun x => pure (f x)) (fun _ _ _ => pure_ok _)
  apply valid.congr
  intro bs
  simp only [pair,readExtension,Grammar.run_bind]
  cases c.symbol.run bs with
  | none => rfl
  | some p =>
    obtain ⟨sym,r⟩ := p
    dsimp only [Option.bind_some];split
    · rfl
    simp only [Grammar.run_bind]
    cases (Grammar.field (if sym = 16 then 2 else if sym = 17 then 3 else 0)).run r with
    | none => rfl
    | some z => cases z;rfl

def loop (c : Code) (r : Repetition) (space n : Nat) (rev : List Nat) : Plan (List Nat) := do
  if space = 0 then return rev.reverse
  if n = 0 then .bad else
    let e ← operation c r
    if fits e space n then
      loop c e.next (space-e.count*cost 15 e.width) (n-e.count)
        (List.replicate e.count e.width ++ rev)
    else .bad
termination_by n
decreasing_by unfold fits at *;omega

theorem loop_ok (short : Limit.Short c 5) (rev : List Nat) :
    Models width n (loop c r s n rev) (prepend rev (lengths c r s n)) := by
  induction n using Nat.strongRecOn generalizing r s rev with
  | ind n ih =>
    rw [loop];split
    next empty =>
      subst s
      refine ⟨trivial,fun bs => ?_⟩
      cases n <;> simp only [prepend,lengths,↓reduceIte,Grammar.run_bind,Grammar.run_pure,
        Option.bind_some,List.append_nil] <;> rfl
    next nz =>
      cases n with
      | zero =>
        refine ⟨trivial,fun bs => ?_⟩
        simp only [prepend,lengths,nz,↓reduceIte,Grammar.run_reject,Grammar.run_bind,Option.bind_none]
        rfl
      | succ n =>
        apply Models.congr (g := readExtension c r >>= continuation c s (n+1) rev) _
          (refineRead nz rev)
        simp only [Nat.succ_ne_zero,↓reduceIte]
        apply (operationOK short).bind (m := n)
        intro e _ _
        rw [continuation];split
        next yes =>
          have := yes.2.1
          exact (ih (n+1-e.count) (by omega) (r := e.next) (s := s-e.count*cost 15 e.width)
            (List.replicate e.count e.width ++ rev)).weaken (by omega)
        next => exact bad_ok

theorem lengths_ok (short : Limit.Short c 5) :
    Models width n (loop c r s n []) (lengths c r s n) := by
  apply (loop_ok short []).congr
  intro bs
  simp only [prepend,Grammar.run_bind,List.reverse_nil,List.nil_append,Grammar.run_pure]
  cases (lengths c r s n).run bs with
  | none => rfl
  | some p => cases p;rfl

end RCompress.Brotli.Staged.Fine
