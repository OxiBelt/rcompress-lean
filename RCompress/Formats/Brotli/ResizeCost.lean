import RCompress.Formats.Brotli.MinWindow
import RCompress.Core.Cost

namespace RCompress.Brotli.Resize
open Wire

def ordinaryWindow (n : Nat) := Window.mk n false

def edits (p : Profile) (w : Window) :=
  if w = p.original then 0 else
    FirstPad.extent w.wire.length
      (FirstPad.work p.original.wire.length w.wire.length p.leading)

def bill (p : Profile) (bytes : Nat) (w : Window) : Cost :=
  ⟨8 * p.price bytes w,edits p w,w.size⟩

def emit (p : Profile) (xs : Bytes) (w : Window) (lanes : Nat) :=
  if w = p.original then xs else (p.patch xs w lanes).apply xs.toArray

variable {shared : Bool} {p : Profile} {u w : Window} {t : ContextTables}
  {d : Sources} {xs out : Bytes}

theorem self_price (ok : Certified t d shared xs out p) :
    p.price xs.length p.original = xs.length := by
  obtain ⟨_,_,bs,_,cut,run,_,rfl,_,leading⟩ := ok
  obtain ⟨pre,tail,len,eq,_⟩ := FirstPad.both run.fit p.original.wire
  rw [Profile.price,leading,len,eq,List.length_append,FirstPad.size]
  omega

theorem emit_eq (ok : Certified t d shared xs out p) (allowed : p.Allows shared w)
    (lanes : Nat) :
    Stream t d shared (emit p xs w lanes) out ∧ (emit p xs w lanes).length = p.price xs.length w ∧
    (w ≠ p.original → (p.patch xs w lanes).prefixBytes.length = edits p w) := by
  rw [emit]
  split
  next same =>
    subst w
    exact ⟨ok.initial,(self_price ok).symm,by simp⟩
  next different =>
    obtain ⟨yes,sz⟩ := ok.correct allowed lanes
    exact ⟨yes,sz,fun _ => by
      rw [Profile.patch,edits,ite_eq_right different]
      exact (FirstPad.sizes ..).1⟩

theorem width (w : Window) : w.wire.length =
    if w.large then 14 else if w.bits = 16 then 1 else if w.bits < 18 then 7 else 4 := by
  simp only [Window.wire]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,low_length] <;> omega

theorem writes_le (p : Profile) (w : Window) :
    edits p w ≤ FirstPad.extent w.wire.length p.leading := by
  rw [edits]
  split
  next => exact Nat.zero_le _
  next =>
    by_cases eq : w.wire.length = p.original.wire.length
    · rw [eq,FirstPad.work_same]
      unfold FirstPad.extent;omega
    · rw [FirstPad.work,ite_eq_right eq]
      exact Nat.le_refl _

theorem favorable (bytes : Nat) (a : u.Valid shared) (b : w.Valid shared)
    (le : u.bits ≤ w.bits) (different : w ≠ p.original)
    (short : u.wire.length ≤ w.wire.length)
    (same : w.wire.length = p.original.wire.length → u.wire.length = w.wire.length) :
    (bill p bytes u).NoWorse (bill p bytes w) := by
  have traffic : edits p u ≤ edits p w := by
    conv => rhs; rw [edits,ite_eq_right different]
    by_cases eq : w.wire.length = p.original.wire.length
    · rw [edits]
      split
      next => exact Nat.zero_le _
      next => rw [same eq];exact Nat.le_refl _
    · rw [FirstPad.work,ite_eq_right eq]
      have := writes_le p u
      unfold FirstPad.extent at *
      omega
  exact ⟨by simp only [bill,Profile.price,FirstPad.extent];omega,traffic,(order a b).mpr le⟩

end RCompress.Brotli.Resize
