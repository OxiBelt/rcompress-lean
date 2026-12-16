import RCompress.Formats.Zstd.Reverse.RepeatShift
import RCompress.Formats.Zstd.Group

namespace RCompress.Zstd.Backward
open LZ

def commands (l : Nat) : List Tagged → List Sequence
  | [] => []
  | (.lit _,_)::xs => commands (l+1) xs
  | (.copy _ n,v)::xs => ⟨l,v,n⟩ :: commands 0 xs

theorem tagged (l : Nat) (xs : List Tagged) :
    commands l xs = retag (Group.groups l (tokens xs)) (offsets xs) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨tok,v⟩ := x
    cases tok with
    | lit b => exact ih _
    | copy d n => exact congrArg (_::·) (ih 0)

theorem shift (l : Nat) (xs : List Tagged) :
    (commands l xs).map Sequence.offset = offsets xs ∧
    (commands l xs).length = (Group.groups l (tokens xs)).length := by
  induction xs generalizing l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨tok,v⟩ := x
    cases tok with
    | lit b => exact ih _
    | copy d n => exact ⟨congrArg (_::·) (ih 0).1,congrArg Nat.succ (ih 0).2⟩

variable {ts : List Token} {v h : Bytes} {xs : List Tagged} {r t : Repeats} {l : Nat}

theorem explicit (ok : Expands Group.limits h ts v) (r : Repeats) (l : Nat) :
    requests r (Group.groups l ts) = some (asks l ts,Group.endpoint r (Group.groups l ts)) := by
  induction ok generalizing r l with
  | nil => rfl
  | @cons h token ts a b edge _ ih =>
    cases token with
    | lit c => exact ih _ _
    | copy d n =>
      have step := (alias_iff.mp (raw_alias r l edge.2.2.1)).1
      simp only [Group.groups,Group.endpoint,requests,resolve_iff.mpr step,ih,asks]
      rfl

theorem projection (ok : Expands Group.limits [] (tokens xs) v)
    (valid : Runs r 0 xs t) (rule : WindowRule) (h : Bytes) (le : v.length ≤ 131072) :
    Executes (Group.ctx rule) r h (Group.pool (tokens xs)) (commands 0 xs) v t := by
  have original := Group.gather rule r (h := h) (a := []) (ok.older h) (by simpa)
  rw [tagged]
  exact original.retag (explicit ok r 0) (erase valid)

theorem marks (valid : Runs r l xs t) :
    requests r (commands l xs) = some (asks l (tokens xs),t) := by
  induction valid with
  | nil => rfl
  | lit _ _ ih => exact ih
  | copy n step same _ ih =>
    simp only [commands,requests,resolve_iff.mpr step,ih,Option.bind_eq_bind,Option.bind_some]
    rw [same];rfl

end RCompress.Zstd.Backward
