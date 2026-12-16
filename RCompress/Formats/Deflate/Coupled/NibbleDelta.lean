import RCompress.Formats.Deflate.Coupled.NibbleCache

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

/-- In a range of identical code-length commands, the two variable
    extra fields move in opposite directions. The high field falls. -/
structure Line where
  start : Nat
  stop : Nat
  seed : Nat
  low : Nat
  high : Nat
  deriving Repr, DecidableEq

def Line.step (l : Line) := 2^l.high-2^l.low
def Line.atIndex (l : Line) (i : Nat) := l.seed - (i-l.start)*l.step

def lines : List Line := [
  ⟨3,10,52359542554724,8,37⟩,
  ⟨11,92,51255325401112,5,37⟩,
  ⟨93,100,51677028963044,8,41⟩,
  ⟨103,138,481027185892,8,29⟩,
  ⟨141,148,47552753958884,18,37⟩,
  ⟨149,230,46449757322136,14,37⟩,
  ⟨231,238,51659092253924,18,41⟩]

def line (id : Fin 7) := lines[id.val]'(by simp [lines])

def which (i : Nat) : Option (Fin 7) :=
  if 3 ≤ i ∧ i ≤ 10 then some 0
  else if 11 ≤ i ∧ i ≤ 92 then some 1
  else if 93 ≤ i ∧ i ≤ 100 then some 2
  else if 103 ≤ i ∧ i ≤ 138 then some 3
  else if 141 ≤ i ∧ i ≤ 148 then some 4
  else if 149 ≤ i ∧ i ≤ 230 then some 5
  else if 231 ≤ i ∧ i ≤ 238 then some 6
  else none

def exceptional (i : Nat) :=
  match i with
  | 0 => 481017978116
  | 1 => 273767447978
  | 2 => 410132659589
  | 101 => 326416425687
  | 102 => 206149736159
  | 139 => 236205812735
  | 140 => 372570986495
  | 239 => 325302861543
  | 240 => 197256011495
  | 241 => 471674641636
  | _ => 0

def suffixWord (i : Nat) :=
  match which i with
  | some j => (line j).atIndex i
  | none => exceptional i

theorem validLines : ∀ j : Fin 7,
    let l := line j
    l.start ≤ l.stop ∧ l.low < l.high ∧ l.high < 48 ∧
      (l.stop-l.start)*l.step < l.seed ∧ l.seed < 2^48 := by decide +kernel

theorem domain : ∀ i : Window,
    (which i.val = none → 0 < exceptional i.val ∧ exceptional i.val < 2^40) ∧
    (∀ j, which i.val = some j → (line j).start ≤ i.val ∧ i.val ≤ (line j).stop) := by
  decide +kernel

end RCompress.Deflate.Coupled.Nibble
