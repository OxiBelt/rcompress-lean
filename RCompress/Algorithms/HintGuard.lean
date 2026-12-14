import RCompress.Algorithms.HintWalk
import RCompress.Algorithms.IndexedGuard

namespace RCompress.Container.Access

def preliminary (k : Nat) (a : Array UInt8) (ptr : Nat) :=
  ptr == 0 || ((fromOffset a ptr).entries.bind (fun (_,s) => check s k)).isSome

theorem more_permissive {w k : Nat} {a : Array UInt8} {ptr : Nat}
    (ok : guardAt w k a ptr = true) : preliminary k a ptr = true := by
  rw [guardAt,Bool.or_eq_true] at ok
  rw [preliminary,Bool.or_eq_true]
  rcases ok with eq|yes
  · exact Or.inl eq
  obtain ⟨left,done⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨⟨_,s⟩,region,seen⟩ := Option.bind_eq_some_iff.mp done
  exact Or.inr (Option.isSome_iff_exists.mpr ⟨left,
    Option.bind_eq_some_iff.mpr ⟨_,region,necessary seen⟩⟩)

def quick (p : Profile) (brief : Bool) (k : Nat) (a : Array UInt8) :=
  if p.paddingAfterFooter then true
  else match a[4]? with
    | none => false
    | some flags =>
      if !(p.convention.footer flags) then true
      else match endReader brief a with
        | none => false
        | some (foot,_) =>
          if foot.size = 0 ∨ foot.size = a.size then preliminary k a foot.directory else false

theorem accepts {p : Profile} {brief : Bool} {k : Nat} {a : Array UInt8}
    (ok : allow p brief k a = true) : quick p brief k a = true := by
  rw [← filter_eq p brief 18] at ok
  rw [filter] at ok
  rw [quick]
  split
  · rfl
  next no =>
    rw [ite_eq_right no] at ok
    cases h : a[4]? with
    | none => rw [h] at ok;contradiction
    | some flags =>
      rw [h] at ok
      dsimp only at ok ⊢
      split
      · rfl
      next on =>
        rw [ite_eq_right on] at ok
        cases endEq : endReader brief a with
        | none => rw [endEq] at ok;contradiction
        | some pair =>
          obtain ⟨f,n⟩ := pair
          rw [endEq] at ok
          dsimp only at ok ⊢
          split
          next fit =>
            rw [ite_eq_left fit] at ok
            exact more_permissive ok
          next bad => rw [ite_eq_right bad] at ok;contradiction

def fast (p : Policy) (s : Brotli.Standard) (brief : Bool) (k : Nat) (a : Array UInt8) :=
  if quick p.profile brief k a then extract p s k a.toList else none

theorem fast_eq (p : Policy) (s : Brotli.Standard) (brief : Bool) (k : Nat) (a : Array UInt8) :
    fast p s brief k a = extract p s k a.toList := by
  rw [fast]
  cases hit : extract p s k a.toList with
  | none => simp
  | some result => rw [ite_eq_left (accepts (passes hit brief))]

end RCompress.Container.Access
