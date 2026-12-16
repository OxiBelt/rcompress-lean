import RCompress.Formats.Deflate.Coupled.MenuAssignment

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

/-- One sixteen-leaf tree. The fifteenth relative index is reserved for EOB. -/
abbrev Window := Fin 242

def contains (a : Window) (x : UInt8) := a.val ≤ x.toNat ∧ x.toNat < a.val+15
instance (a : Window) (x : UInt8) : Decidable (contains a x) := by unfold contains;infer_instance

def residual (a : Window) := min (min a.val (241-a.val)) (max a.val (241-a.val)-138)
def compact (a : Window) := residual a = 0

instance (a : Window) : Decidable (compact a) := by unfold compact;infer_instance

theorem compact_iff (a : Window) :
    compact a ↔ a.val = 0 ∨ (103 ≤ a.val ∧ a.val ≤ 138) ∨ a.val = 241 := by
  unfold compact residual
  omega

def origin (i : Nat) : Window :=
  match i with
  | 0 => 0
  | 1 => 103
  | 2 => 118
  | 3 => 133
  | 4 => 241
  | _ => 138

theorem origins : ∀ i : Fin 6, compact (origin i.val) := by decide +kernel

theorem find {x : UInt8} : Band.Region x.toNat ↔
    Band.rank x.toNat < 6 ∧ contains (origin (Band.rank x.toNat)) x := by
  have hi := x.toNat_lt
  unfold Band.rank Band.Region contains
  repeat' first | omega | split
  all_goals simp [origin] <;> omega

theorem covers {a : Window} (ok : compact a) {x : UInt8} (hit : contains a x) :
    Band.Region x.toNat := by
  have := (compact_iff a).mp ok
  unfold contains at hit
  unfold Band.Region
  omega

theorem endpoints (a : Window)
    (all : ∀ x, contains a x → Band.Region x.toNat) : compact a := by
  have check (i : Nat) (lo : a.val ≤ i) (hi : i < a.val+15) : Band.Region i := by
    have eq : (UInt8.ofNat i).toNat = i := by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    exact eq ▸ all (UInt8.ofNat i) (by unfold contains;rw [eq];omega)
  have first := check a.val (by omega) (by omega)
  have last := check (a.val+14) (by omega) (by omega)
  unfold Band.Region at first last
  rw [compact_iff]
  omega

end RCompress.Deflate.Coupled.Nibble
