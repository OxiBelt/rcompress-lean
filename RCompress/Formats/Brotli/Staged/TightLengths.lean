import RCompress.Formats.Brotli.Staged.StageAtoms

namespace RCompress.Brotli.Staged.Fine
open Wire Run Script

variable {c : Code} {r : Repetition} {s n cap : Nat} {e : Extension}
  {bs rest : Bits} {ws : List Nat}

theorem resize (got : (lengths c r s n).run bs = some (ws,rest)) (fit : ws.length ≤ cap) :
    (lengths c r s cap).run bs = some (ws,rest) := by
  obtain ⟨sum,last⟩ := Aux.lengths_stop got
  obtain ⟨_,_,_,path,active,rfl⟩ := inverse got
  rw [← sum]
  exact path.read active fit last rest

def checkTail (n : Nat) (e : Extension) (ys : List Nat) (rev : List Nat) :=
  if e.count+ys.length ≤ n then some (rev.reverse ++ (List.replicate e.count e.width ++ ys))
  else none

theorem shorter (pos : 0 < e.count) (hi : e.count ≤ n+1) (rev : List Nat) (bs : Bits) :
    (prepend (List.replicate e.count e.width ++ rev)
        (lengths c e.next s (n+1-e.count))).run bs =
      ((lengths c e.next s n).run bs).bind fun (ys,r) =>
        (checkTail (n+1) e ys rev).map fun zs => (zs,r) := by
  rw [prepend,Grammar.run_bind]
  cases got : (lengths c e.next s n).run bs with
  | none =>
    cases hit : (lengths c e.next s (n+1-e.count)).run bs with
    | none => rfl
    | some p =>
      obtain ⟨w,_⟩ := p
      have len := (widths_valid hit).1
      rw [resize hit (by omega : w.length ≤ n)] at got;contradiction
  | some p =>
    obtain ⟨ws,r⟩ := p
    dsimp only [Option.bind_some,checkTail]
    split
    next enough =>
      rw [resize got (by omega : ws.length ≤ n+1-e.count)]
      simp [List.reverse_replicate]
    next long =>
      cases hit : (lengths c e.next s (n+1-e.count)).run bs with
      | none => rfl
      | some p =>
        obtain ⟨w,_⟩ := p
        have len := (widths_valid hit).1
        rw [resize hit (by omega : w.length ≤ n)] at got
        cases got
        omega

def fits (e : Extension) (s n : Nat) :=
  e.width ≤ 15 ∧ 0 < e.count ∧ e.count ≤ n ∧ e.count * cost 15 e.width ≤ s

instance (e : Extension) (s n : Nat) : Decidable (fits e s n) := by unfold fits;infer_instance

def continuation (c : Code) (s n : Nat) (rev : List Nat) (e : Extension) :=
  if fits e s n then
    prepend (List.replicate e.count e.width ++ rev)
      (lengths c e.next (s-e.count*cost 15 e.width) (n-e.count))
  else Grammar.reject

theorem refineRead (nz : s ≠ 0) (rev : List Nat) (bs : Bits) :
    (readExtension c r >>= continuation c s (n+1) rev).run bs =
      (prepend rev (lengths c r s (n+1))).run bs := by
  rw [Grammar.run_bind,prepend,Grammar.run_bind,lengths,ite_eq_right nz,Grammar.run_bind]
  cases (readExtension c r).run bs with
  | none => rfl
  | some p =>
    obtain ⟨e,xs⟩ := p
    dsimp only [Option.bind_some,continuation,fits];split
    next yes =>
      rw [shorter yes.2.1 yes.2.2.1,Grammar.run_bind]
      cases (lengths c e.next (s-e.count*cost 15 e.width) n).run xs with
      | none => rfl
      | some pair =>
        obtain ⟨ys,rest⟩ := pair
        dsimp only [Option.bind_some,checkTail];split <;> rfl
    next => rfl

/-- Removing the count comparison admits three widths into one slot. -/
theorem underflow :
    let u := extend ⟨15,0,0⟩ 16 0
    u.count = 3 ∧ (readExtension (.single 16) ⟨15,0,0⟩).run [false,false] = some (u,[]) ∧
    (lengths (.single 16) ⟨15,0,0⟩ 3 1).run [false,false] = none ∧
    (prepend [15,15,15] (lengths (.single 16) u.next 0 (1-u.count))).run [] =
      some ([15,15,15],[]) := ⟨rfl,rfl,rfl,rfl⟩

end RCompress.Brotli.Staged.Fine
