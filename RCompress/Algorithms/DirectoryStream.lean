import RCompress.Cost.DirectoryRetention
import RCompress.Algorithms.HintGuard

namespace RCompress.Container.Access.Cache

def admit (k : Nat) (a : Array UInt8) (ptr : Nat) :=
  ptr == 0 || ((fromOffset a ptr).entries.bind (fun (_,s) => (run s k).1)).isSome

theorem admit_eq (k : Nat) (a : Array UInt8) (ptr : Nat) :
    admit k a ptr = preliminary k a ptr := by
  simp only [admit,preliminary,(bounded _ _).1]

def guard (p : Profile) (brief : Bool) (k : Nat) (a : Array UInt8) :=
  if p.paddingAfterFooter then true
  else match a[4]? with
    | none => false
    | some flags =>
      if !(p.convention.footer flags) then true
      else match endReader brief a with
        | none => false
        | some (foot,_) =>
          if foot.size = 0 ∨ foot.size = a.size then admit k a foot.directory else false

theorem guard_eq (p : Profile) (brief : Bool) (k : Nat) (a : Array UInt8) :
    guard p brief k a = quick p brief k a := by
  cases flags : a[4]? <;> cases footer : endReader brief a <;>
    simp only [guard,quick,flags,footer,admit_eq]

def decode (p : Policy) (s : Brotli.Standard) (brief : Bool) (k : Nat) (a : Array UInt8) :=
  if guard p.profile brief k a then extract p s k a.toList else none

theorem exact (p : Policy) (s : Brotli.Standard) (brief : Bool) (k : Nat) (a : Array UInt8) :
    decode p s brief k a = extract p s k a.toList := by
  rw [decode,guard_eq];exact fast_eq ..

end RCompress.Container.Access.Cache
