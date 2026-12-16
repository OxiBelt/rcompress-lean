import RCompress.Formats.Deflate.Coupled.NibbleInverse

namespace RCompress.Deflate.Coupled.Nibble.Probe
open Wire

abbrev Index := Fin 11

def atByte (bs : Bytes) (i : Index) := (bs[i.val]?.getD 0).toNat

/-- Origins that have a unique value at offset eight. -/
def immediate (m : Nat) : Option Nat :=
  if m = 23 then some 140 else if m = 86 then some 102 else if m = 98 then some 101
  else if m = 171 then some 139 else if m = 190 then some 239
  else if m = 222 then some 240 else if m = 255 then some 241
  else if m ≤ 29 ∧ m%4 = 1 then some (141+m/4)
  else if 215 ≤ m ∧ m ≤ 243 ∧ m%4 = 3 ∧ m ≠ 231 ∧ m ≠ 239 then some (231+(m-215)/4)
  else none

def right (m : Nat) : Bool := m%64 == 59

def fromRight (m r : Nat) := 146+4*(r-72)+m/64

def fromLeft (m l : Nat) :=
  if 160 ≤ m ∧ m ≤ 170 then 11+8*(m-160)+l/32
  else if m = 116 ∨ m = 244 then l+11
  else if m = 189 then (if l = 170 then 1 else 2)
  else if m = 231 then (if l = 221 then 0 else 235)
  else if m = 239 then (if l = 220 then 237 else l-61)
  else 242

def classify (l m r : Nat) : Nat :=
  match immediate m with
  | some i => i
  | none => if right m then fromRight m r else fromLeft m l

def fixed (bs : Bytes) := classify (atByte bs 7) (atByte bs 8) (atByte bs 9)

def observe (a : Window) (i : Index) := atByte (Packed.calculated a) i

set_option maxHeartbeats 3000000 in
theorem table : ∀ a : Window, fixed (Packed.calculated a) = a.val := by decide +kernel

theorem observe_eq (a : Window) (bs : Bytes) (i : Index) :
    atByte (lead a ++ bs) i = observe a i := by
  have lo := (span a).1
  rw [atByte,List.getElem?_append_left (by rw [length];omega),
    observe,Packed.calculated_eq]
  rfl

theorem complete (a : Window) (bs : Bytes) : fixed (lead a ++ bs) = a.val := by
  rw [fixed,observe_eq,observe_eq,observe_eq]
  exact table a

end RCompress.Deflate.Coupled.Nibble.Probe
