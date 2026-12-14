import RCompress.Cost.PriceLarge
import RCompress.Formats.Brotli.ResizeCost

namespace RCompress.Brotli.Bridge.Menu
open Wire Resize

/-- An ordinary declaration is enough whenever the lowest reachable
    exponent fits. Above that exponent the grammar is forced. -/
def level (p : Image) := exponent (min p.source.size p.demand)
def first (p : Image) : Window := ⟨level p,decide (24 < level p)⟩
def other (p : Image) : Window := ⟨if level p ≤ 16 then 16 else 18,false⟩

variable {p : Image} {target shared : Bool} {w : Window}
  {t : ContextTables} {d : Sources} {file : Bytes} {k : Nat}

theorem allowed_iff (ok : p.Valid t d shared k file)
    (win : w.Valid target) :
    p.Allows target w ↔ level p ≤ w.bits ∧
      (p.source.size < p.demand → w.bits = level p) := by
  rw [aligned_modes ok win,level]
  split
  next pinned =>
    rw [Nat.min_eq_left (Nat.le_of_lt pinned),retract ok.1]
    omega
  next free =>
    rw [Nat.min_eq_right (Nat.le_of_not_gt free)]
    omega

theorem first_valid (ok : p.Valid t d shared k file) (yes : p.Allows target w) :
    p.Allows target (first p) ∧ level p ≤ w.bits := by
  obtain ⟨low,_⟩ := (allowed_iff ok yes.1).mp yes
  have valid := yes.1.2
  have range : (first p).Valid target := by
    refine ⟨Nat.le_max_left ..,?_⟩
    simp only [first,decide_eq_true_eq]
    split
    · split at valid
      · exact ⟨valid.1,by omega⟩
      · omega
    · omega
  exact ⟨(allowed_iff ok range).mpr ⟨Nat.le_refl _,fun _ => rfl⟩,low⟩

theorem other_valid (ok : p.Valid t d shared k file) (yes : p.Allows target w)
    (strict : level p < w.bits) (better : w.large = false)
    (short : w.wire.length < (first p).wire.length) :
    p.Allows target (other p) ∧ (other p).bits ≤ w.bits ∧
      (other p).wire.length ≤ w.wire.length := by
  have hi : w.bits ≤ 24 := by simpa [Window.Valid,better] using yes.1.2
  have pinned := ((allowed_iff ok yes.1).mp yes).2
  have legal : (other p).Valid target := by
    simp only [Window.Valid,other,Bool.false_eq_true,↓reduceIte]
    split <;> omega
  rw [allowed_iff ok legal,width,width]
  rw [width,width] at short
  simp only [first,other,better,show ¬24 < level p by omega,
    decide_false,Bool.false_eq_true,↓reduceIte] at short ⊢
  repeat' first | omega | split at short | split

/-- The query key is computed once. No selector below renders a wire. -/
structure Key where
  ordinaryId : Nat
  extended : Nat
  deriving Repr, BEq, DecidableEq

def key (p : Image) : Key := ⟨Spectrum.tag p.rows,Spectrum.extendedPrice p.rows⟩

def Key.bytes (z : Key) (w : Window) :=
  if w.large then z.extended else Spectrum.answer z.ordinaryId w.wire.length

theorem prices (p : Image) (legal : w.Valid target) :
    (key p).bytes w = (serialize w p.rows).length := by
  cases mode : w.large with
  | false =>
    simp only [key,Key.bytes,mode,Bool.false_eq_true,↓reduceIte]
    exact Spectrum.answer_id _ legal mode
  | true =>
    simp only [key,Key.bytes,mode,↓reduceIte]
    exact (Spectrum.large_price _ mode _).symm

end RCompress.Brotli.Bridge.Menu
