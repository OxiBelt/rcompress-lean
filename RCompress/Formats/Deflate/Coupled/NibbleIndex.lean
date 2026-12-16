import RCompress.Formats.Deflate.Coupled.NibbleClass

namespace RCompress.Deflate.Coupled.Nibble.Probe
open Wire

def Twin (i : Index) (a b : Window) :=
  a ≠ b ∧ ∀ j : Index, j ≠ i → observe a j = observe b j

theorem seven : Twin 7 11 12 := by unfold Twin;decide +kernel
theorem eight : Twin 8 11 19 := by unfold Twin;decide +kernel
theorem nine : Twin 9 149 153 := by unfold Twin;decide +kernel

def Separates (keys : List Index) :=
  ∀ a b, (∀ j ∈ keys, observe a j = observe b j) → a = b

theorem required {keys : List Index} (ok : Separates keys)
    {i : Index} {a b : Window} (w : Twin i a b) : i ∈ keys := by
  apply Classical.byContradiction
  intro no
  exact w.1 (ok a b (fun j hit => w.2 j (by rintro rfl;contradiction)))

theorem fixed_iff (keys : List Index) :
    Separates keys ↔ 7 ∈ keys ∧ 8 ∈ keys ∧ 9 ∈ keys := by
  constructor
  · exact fun ok => ⟨required ok seven,required ok eight,required ok nine⟩
  · rintro ⟨l,m,r⟩ a b agree
    apply Fin.ext
    rw [← table a,← table b]
    change classify (observe a 7) (observe a 8) (observe a 9) =
      classify (observe b 7) (observe b 8) (observe b 9)
    rw [agree 7 l,agree 8 m,agree 9 r]

theorem smallest {keys : List Index} (ok : Separates keys) : 3 ≤ keys.length := by
  have h := (fixed_iff keys).mp ok
  rcases keys with _|⟨a,(_|⟨b,(_|t)⟩)⟩
  all_goals simp at h ⊢ <;> grind

end RCompress.Deflate.Coupled.Nibble.Probe
