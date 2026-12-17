import RCompress.Formats.Container.Layout

namespace RCompress.Container.Profiles

def opposite : Convention → Convention
  | .main => .ordering
  | .ordering => .main

def reverseProfile (p : Profile) : Profile := {p with convention := opposite p.convention}

def toggle (b : UInt8) := b ^^^ 4

theorem toggleFacts (b : UInt8) :
    toggle (toggle b) = b ∧ toggle b ≠ b ∧
      (toggle b).toNat % 4 = b.toNat % 4 ∧ (toggle b).toNat/8 = b.toNat/8 ∧
      bitTwo (toggle b) = !bitTwo b := by
  have all : ∀ i : Fin 256, let a := i.val.toUInt8
    toggle (toggle a) = a ∧ toggle a ≠ a ∧
      (toggle a).toNat % 4 = a.toNat % 4 ∧ (toggle a).toNat/8 = a.toNat/8 ∧
      bitTwo (toggle a) = !bitTwo a := by decide +kernel
  simpa using all ⟨b.toNat,b.toNat_lt⟩

theorem meaning (p : Profile) (b : UInt8) :
    (reverseProfile p).convention.footer (toggle b) = p.convention.footer b := by
  have h := (toggleFacts b).2.2.2.2
  cases rule : p.convention <;> simp [reverseProfile,opposite,rule,Convention.footer,h]

theorem involution (p : Profile) : reverseProfile (reverseProfile p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> rfl

end RCompress.Container.Profiles
