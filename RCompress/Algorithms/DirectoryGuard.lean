import RCompress.Cost.DirectoryVolume
import RCompress.Formats.Container.Credit

namespace RCompress.Container.Access

/-- This check is only a necessary condition. On a pass, perform
    the full validation. The optional trailing-padding profile
    provides no bounded physical-end guarantee. -/
def allow (p : Profile) (brief : Bool) (limit : Nat) (a : Array UInt8) :=
  if p.paddingAfterFooter then true
  else match listing p.convention brief a with
    | none => false
    | some none => true
    | some (some rs) => decide (volume rs ≤ limit)

def guarded (p : Policy) (s : Brotli.Standard) (brief : Bool) (limit : Nat) (a : Array UInt8) :=
  if allow p.profile brief limit a then extract p s limit a.toList else none

variable {p : Policy} {s : Brotli.Standard} {k : Nat} {a : Array UInt8} {archive : Archive}

theorem passes (ok : extract p s k a.toList = some archive) (brief : Bool) :
    allow p.profile brief k a = true := by
  obtain ⟨f,valid,_,bound⟩ := (extract_iff.mp ok).materialized
  rw [allow]
  split
  next => rfl
  next no =>
    have physical : p.profile.paddingAfterFooter = false := by simpa using no
    rw [listing_exact physical valid]
    cases listed f.entries <;> simp [prices,bound]

theorem identical (p : Policy) (s : Brotli.Standard) (brief : Bool) (k : Nat)
    (a : Array UInt8) : guarded p s brief k a = extract p s k a.toList := by
  rw [guarded]
  cases hit : extract p s k a.toList with
  | none => simp
  | some archive => rw [ite_eq_left (passes hit brief)]

theorem refusal (s : Brotli.Standard) {brief : Bool} (no : allow p.profile brief k a = false) :
    extract p s k a.toList = none := by rw [← identical p s brief,guarded,no];rfl

end RCompress.Container.Access
