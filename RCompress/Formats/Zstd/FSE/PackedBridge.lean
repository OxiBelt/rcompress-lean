import RCompress.Formats.Zstd.FSE.PackedTable
import RCompress.Cost.PositionLimit

namespace RCompress.Zstd.FSE.Fields
open Wire

variable {logMax slots : Nat} {xs tail : Bytes} {t : Table}

theorem fixed : readTable logMax (some slots) xs = some (t,tail) ↔
    ∃ d front, DescriptionSpec logMax slots d front ∧
      xs = front++tail ∧ t = build d.log d.weights := by
  constructor
  · intro hit
    obtain ⟨_,_,_,which,ok,eq,built⟩ := parsed hit
    have same := Option.some.inj (which.resolve_left (by simp))
    subst slots;exact ⟨_,_,ok,eq,built⟩
  · rintro ⟨_,_,ok,rfl,rfl⟩;exact emits (.inr rfl) ok tail

theorem free : readTable logMax none xs = some (t,tail) ↔
    ∃ cap d front, DescriptionSpec logMax cap d front ∧
      xs = front++tail ∧ t = build d.log d.weights := by
  constructor
  · intro hit
    obtain ⟨_,_,_,_,ok,eq,built⟩ := parsed hit
    exact ⟨_,_,_,ok,eq,built⟩
  · rintro ⟨_,_,_,ok,rfl,rfl⟩;exact emits (.inl rfl) ok tail

theorem exact (logMax : Nat) (size : Option Nat) (xs : Bytes) :
    readTable logMax size xs =
      Compact.readTable logMax (size.getD (symbolBudget xs.length)) xs := by
  apply Option.ext;rintro ⟨t,tail⟩
  cases size with
  | some n => rw [fixed,Compact.exact];rfl
  | none =>
    rw [free,Compact.exact]
    constructor
    · rintro ⟨_,d,front,ok,rfl,rfl⟩
      exact ⟨_,_,ok.resize (Nat.le_trans ok.bound (by
        change symbolBudget front.length ≤ symbolBudget (front++tail).length
        unfold symbolBudget;rw [List.length_append];omega)),rfl,rfl⟩
    · rintro ⟨d,front,ok,eq,built⟩;exact ⟨_,_,_,ok,eq,built⟩

end RCompress.Zstd.FSE.Fields
