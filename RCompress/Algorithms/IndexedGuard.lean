import RCompress.Algorithms.DirectoryCut
import RCompress.Algorithms.DirectoryGuard

namespace RCompress.Container.Access

def filter (p : Profile) (brief : Bool) (w k : Nat) (a : Array UInt8) : Bool :=
  if p.paddingAfterFooter then true
  else match a[4]? with
    | none => false
    | some flags =>
      if !(p.convention.footer flags) then true
      else match endReader brief a with
        | none => false
        | some (foot,_) =>
          if foot.size = 0 ∨ foot.size = a.size then guardAt w k a foot.directory else false

theorem materialize (p : Profile) (brief : Bool) (k : Nat) (a : Array UInt8) :
    allow p brief k a =
      if p.paddingAfterFooter then true else enough k (index p.convention brief a) := by
  rw [allow,listing]
  cases index p.convention brief a with
  | none => rfl
  | some value =>
    cases value with
    | none => rfl
    | some d => cases seen : rows d <;> simp [enough,seen]

theorem filter_eq (p : Profile) (brief : Bool) (w k : Nat) (a : Array UInt8) :
    filter p brief w k a = allow p brief k a := by
  rw [materialize,filter,index]
  split
  · rfl
  · cases a[4]? with
    | none => rfl
    | some flags =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rfl
      · cases endReader brief a with
        | none => rfl
        | some hit =>
          obtain ⟨foot,n⟩ := hit
          simp only [Option.bind_some]
          split
          · exact exactly ..
          · rfl

def guardedAt (p : Policy) (s : Brotli.Standard) (brief : Bool) (w k : Nat) (a : Array UInt8) :=
  if filter p.profile brief w k a then extract p s k a.toList else none

theorem equal (p : Policy) (s : Brotli.Standard) (brief : Bool) (w k : Nat) (a : Array UInt8) :
    guardedAt p s brief w k a = extract p s k a.toList := by
  rw [guardedAt,filter_eq];exact identical ..

end RCompress.Container.Access
