import RCompress.Formats.Deflate.Learned.LearnedNibbles

namespace RCompress.Deflate.Learned.Quote
open LZ RCompress.Zstd.Huffman.Fields

inductive Layout where
  | expanded | paired | widths
  deriving Repr, DecidableEq, BEq

def menu := [Layout.expanded,.paired,.widths]

/-- Capture the tables once when building the function. -/
def reader (b : Model) : Layout → Token → Nat
  | .expanded =>
    let p := compress (make b)
    fun t => match t with
      | .lit u => nibble p.literal u.toNat
      | .copy _ _ => p.lookup t
  | .paired =>
    let p := bySymbol b
    fun t => match t with
      | .lit u => nibble p.literal u.toNat
      | .copy _ _ => p.lookup t
  | .widths => price (nibbles b)

theorem prices (b : Model) (layout : Layout) {t : Token}
    (ok : permitted fixedLL fixedD (some t)) :
    reader b layout t = read (make b) t := by
  cases layout with
  | widths => exact agrees b ok
  | expanded =>
    rw [← same b ok]
    cases t with
    | lit _ => exact nibble_eq _ _
    | copy => rfl
  | paired =>
    rw [← equivalent b ok]
    cases t with
    | lit _ => exact nibble_eq _ _
    | copy => rfl

structure Bill where
  bytes : Nat
  reads : Nat
  bands : Nat
  extras : Nat
  deriving Repr, BEq

def bill (l c : Nat) : Layout → Bill
  | .expanded => ⟨307,l+4*c,c,0⟩
  | .paired => ⟨165,l+4*c,2*c,0⟩
  | .widths => ⟨158,l+2*c,2*c,2*c⟩

def better (a b : Bill) :=
  decide (a.bytes ≤ b.bytes ∧ a.reads ≤ b.reads ∧ a.bands ≤ b.bands ∧ a.extras ≤ b.extras)

def efficient (l c : Nat) (x : Layout) :=
  !menu.any (fun y => decide (y ≠ x) && better (bill l c y) (bill l c x))

theorem frontier (l c : Nat) (x : Layout) :
    efficient l c x ↔ 0 < c ∨ x = .widths := by
  cases x <;> simp [efficient,menu,better,bill] <;> omega

theorem exact (l c : Nat) :
    menu.filter (efficient l c) = if c = 0 then [.widths] else menu := by
  by_cases zero : c = 0
  · subst c
    simp [menu,frontier]
  · have yes : ∀ x, efficient l c x := fun x => (frontier ..).mpr (.inl (by omega))
    rw [List.filter_eq_self.mpr (fun x _ => yes x),ite_eq_right zero]

end RCompress.Deflate.Learned.Quote
