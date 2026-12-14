import RCompress.Spec.NarrowCoding

namespace RCompress.Brotli.Bridge
open Wire

/-- The two mode-independent distance parameters on the wire,
    before scaling the number of direct distances by 2^post. -/
structure Layout where
  post : Nat
  unit : Nat
  deriving Repr, DecidableEq

namespace Layout

def params (a : Layout) (large : Bool) : Distances :=
  ⟨a.post,a.unit * 2^a.post,large⟩

def Valid (a : Layout) := a.post < 4 ∧ a.unit < 16
def count (a : Layout) (large : Bool) := (a.params large).alphabet
def width (a : Layout) (large : Bool) := alphabetBits (a.count large)
def extra (a : Layout) := a.width true - a.width false

/-- Two extra bits occur in four disjoint parts of the wire grid. -/
def double (a : Layout) : Bool :=
  (a.post == 0 && a.unit == 0) || (a.post == 1 && a.unit ≤ 8) ||
  (a.post == 2 && 1 ≤ a.unit && a.unit ≤ 12) ||
  (a.post == 3 && 3 ≤ a.unit && a.unit ≤ 14)

variable {a : Layout} {s : Nat} {c : Code}

theorem physical (ok : a.Valid) (b : Bool) : (a.params b).Physical := by
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) (show a.post ≤ 3 from Nat.le_of_lt_succ ok.1)
  exact ⟨Nat.le_of_lt_succ ok.1,Nat.mul_le_mul (Nat.le_of_lt_succ ok.2) scale⟩

theorem grid (ok : a.Valid) :
    64 ≤ a.count false ∧ a.count false ≤ 520 ∧
    140 ≤ a.count true ∧ a.count true ≤ 1128 ∧
    a.width true = a.width false + (if a.double then 2 else 1) ∧
    a.count false < (a.params true).cutoff 31 := by
  have table : ∀ p : Fin 4, ∀ q : Fin 16,
      let x := Layout.mk p.val q.val
      64 ≤ x.count false ∧ x.count false ≤ 520 ∧
      140 ≤ x.count true ∧ x.count true ≤ 1128 ∧
      x.width true = x.width false + (if x.double then 2 else 1) ∧
      x.count false < (x.params true).cutoff 31 := by decide +kernel
  exact table ⟨_,ok.1⟩ ⟨_,ok.2⟩

theorem price (ok : a.Valid) :
    a.width true = a.width false + a.extra ∧ 1 ≤ a.extra ∧ a.extra ≤ 2 := by
  have h := (grid ok).2.2.2.2.1
  unfold extra
  split at h <;> omega

theorem lift31 (ok : a.Valid) (small : s < a.count false) : (a.params true).legalAt 31 s :=
  (Distances.legal_cut (physical ok true) (by decide)).mpr
    (Nat.lt_trans small (grid ok).2.2.2.2.2)

theorem both (ok : a.Valid) (small : s < a.count false) (b : Bool) : (a.params b).allowed s := by
  cases b with
  | false => exact ⟨small,.inl rfl⟩
  | true =>
    obtain ⟨bound,h|h|h⟩ := lift31 ok small
    · contradiction
    · exact ⟨bound,.inr (.inl h)⟩
    · exact ⟨bound,.inr (.inr (by omega))⟩

theorem accepted31 (ok : a.Valid) (small : c.Limited (a.count false)) :
    Bounded.allowed (a.params true) 31 c := by
  have bound := fun i active => (lift31 ok (small i active)).1
  exact (Bounded.accepted (physical ok true) (by decide) bound).mpr
    (fun i hit => Nat.lt_trans (small i hit) (grid ok).2.2.2.2.2)

theorem approved (ok : a.Valid) (small : c.Limited (a.count false)) (b : Bool) :
    distanceBookOK (a.params b) c := by
  cases b with
  | false => rfl
  | true => exact Narrow.wider (accepted31 ok small)

theorem same_distance (ok : a.Valid) (small : s < a.count false) (r : Recent) (u v : Bool) :
    (a.params u).distance r s = (a.params v).distance r s := by
  rw [Distances.distance,Distances.distance,ite_eq_left (both ok small u),
    ite_eq_left (both ok small v)]
  rfl

end Layout
end RCompress.Brotli.Bridge
