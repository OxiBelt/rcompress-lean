import RCompress.Formats.Deflate.Coupled.NibbleOptimal

namespace RCompress.Deflate.Coupled.Nibble.Probe
open Wire

/-- Exploit origins uniquely identified by byte seven. On a miss,
    reuse this byte in the three-byte classifier. -/
def quick (x : Nat) : Option Nat :=
  if 64 ≤ x ∧ x ≤ 71 then some (x-61)
  else if (82 ≤ x ∧ x ≤ 89 ∧ x ≠ 88) ∨ (92 ≤ x ∧ x ≤ 127 ∧ x ≠ 120) then some (x+11)
  else if x = 221 then some 0 else if x = 170 then some 1 else if x = 133 then some 2
  else if x = 215 then some 101 else if x = 223 then some 102 else none

def shortcut (xs : Bytes) :=
  let x := atByte xs 7
  match quick x with
  | some i => i
  | none => classify x (atByte xs 8) (atByte xs 9)

theorem early : ∀ a : Window,
    (quick (observe a 7)).getD a.val = a.val := by decide +kernel

theorem shortcut_ok (a : Window) (xs : Bytes) : shortcut (lead a++xs) = a.val := by
  have h := early a
  simp only [shortcut,observe_eq]
  cases e : quick (observe a 7) with
  | some i => rw [e] at h;exact h
  | none => exact table a

def shortCost (a : Window) := if (quick (observe a 7)).isSome then 1 else 3

def total (traffic : List Window) (price : Window → Nat) :=
  (traffic.map price).sum

theorem optimal {p : Plan} (ok : p.exact) (traffic : List Window) :
    total traffic adaptive.cost ≤ total traffic p.cost := by
  induction traffic with
  | nil => exact Nat.le_refl _
  | cons a as ih => exact Nat.add_le_add (pointwise ok a) ih

theorem trade :
    (shortCost 103 = 1 ∧ adaptive.cost 103 = 2) ∧
    (adaptive.cost 139 = 1 ∧ shortCost 139 = 3) := by decide +kernel

end RCompress.Deflate.Coupled.Nibble.Probe
