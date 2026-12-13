import RCompress.Cost.MemberSize

namespace RCompress.Gzip.Incremental
open Envelope

def rest (k : Nat) (xs : Bytes) := readMany k (xs.length/20) xs

def completion (s : State) (xs : Bytes) : Option Bytes := do
  let (out,left,tail) ← (feed s xs).extract
  let more ← rest left tail
  return out++more

variable {out xs ys : Bytes} {k : Nat} {s t : State}

theorem rest_iff :
    rest k xs = some out ↔ out.length ≤ k ∧ Many out xs :=
  ⟨fun e => many_sound e,fun h => h.2.short h.1 (Nat.le_refl _)⟩

theorem completion_eq (k : Nat) (xs : Bytes) : completion (initial k) xs = Gzip.decode k xs := by
  apply Option.ext
  intro out
  rw [decode_iff]
  constructor
  · intro hit
    obtain ⟨⟨part,left,tail⟩,got,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨other,after,ret⟩ := Option.bind_eq_some_iff.mp more
    cases ret
    obtain ⟨rfl,head⟩ := member.mp got
    obtain ⟨bound,front,legal,rfl⟩ := member_iff.mp head
    obtain ⟨fit,valid⟩ := rest_iff.mp after
    have size := legal.bound
    exact ⟨by rw [List.length_append];omega,
      List.ne_nil_of_length_pos (by rw [List.length_append];omega),.cons legal valid⟩
  · rintro ⟨le,nonempty,path⟩
    cases path with
    | nil => contradiction
    | @cons x y a b first later =>
      rw [List.length_append] at le
      have one : (feed (initial k) (a++b)).extract = some (x,k-x.length,b) :=
        member.mpr ⟨rfl,member_iff.mpr ⟨by omega,_,first,rfl⟩⟩
      have two : rest (k-x.length) b = some y := rest_iff.mpr ⟨by omega,later⟩
      simp [completion,one,two]

theorem nonempty (k : Nat) (xs : Bytes) (live : xs ≠ []) :
    rest k xs = completion (initial k) xs := by
  rw [completion_eq]
  apply Option.ext
  intro out
  simp only [rest_iff,decode_iff,File,live,ne_eq,not_false_eq_true,true_and]

def continueWith (result : Result State) (ys : Bytes) : Option Bytes :=
  match result with
  | .error _ => none
  | .more out next => (completion next ys).map (out++·)
  | .done out left tail => (rest left (tail++ys)).map (out++·)

theorem complete_more (ok : wrapper.machine.valid s) (xs ys : Bytes) :
    completion s (xs++ys) = continueWith (feed s xs) ys := by
  have eq := congrArg Result.extract (wrapper.machine.balance ok xs ys)
  rw [Result.view_extract,Result.view_extract] at eq
  change (feed s (xs++ys)).extract = ((feed s xs).after feed ys).extract at eq
  rw [completion,eq]
  cases feed s xs with
  | error => rfl
  | done out left tail =>
    simp only [Result.after,Result.extract,Option.bind_eq_bind,Option.bind_some,continueWith]
    cases rest left (tail++ys) <;> rfl
  | more out next =>
    rw [Result.after,continueWith,completion]
    cases feed next ys with
    | error | more => rfl
    | done part left tail =>
      simp only [Result.add,Result.extract,Option.bind_eq_bind,Option.bind_some]
      cases rest left tail <;> simp [List.append_assoc]

theorem incomplete (ok : wrapper.machine.valid s) (hit : feed s xs = .more out t) :
    completion t [] = none := by
  have broken : completion s xs = none := by rw [completion,hit];rfl
  have eq := complete_more ok xs []
  rw [List.append_nil,broken,hit,continueWith] at eq
  cases after : completion t [] with
  | none => rfl
  | some value => rw [after] at eq;contradiction

end RCompress.Gzip.Incremental
