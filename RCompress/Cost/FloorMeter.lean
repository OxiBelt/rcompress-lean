import RCompress.Cost.FloorPalette

namespace RCompress.Deflate.Dynamic.Floor
open PrefixCode Wire

structure Totals where
  direct : Nat := 0
  repeats : Nat := 0
  longs : Nat := 0
  zeros : Nat := 0

def Totals.plus (s t : Totals) : Totals :=
  ⟨s.direct+t.direct,s.repeats+t.repeats,s.longs+t.longs,s.zeros+t.zeros⟩

def Totals.bill (s : Totals) (p : Prices) :=
  s.direct*p.pos + s.repeats*(p.rep+2) + s.longs*(p.big+7) + s.zeros*p.small

def Totals.live (s : Totals) (p : Prices) :=
  (0 < s.direct → 0 < p.pos) ∧ (0 < s.repeats → 0 < p.rep) ∧
  (0 < s.longs → 0 < p.big) ∧ (0 < s.zeros → 0 < p.small)

structure First (p : Prices) (prev : Option Nat) (w n bits : Nat) (s : Totals) : Prop where
  price : s.bill p ≤ bits
  live : s.live p
  capacity : 2*n ≤ 5*bits+236*s.longs
  active : 0 < w → n ≤ s.direct+6*s.repeats
  entry : prev.getD 0 = 0 → 0 < w → 0 < s.direct
  exit : 0 < prev.getD 0 → w = 0 → 0 < s.zeros+s.longs

theorem first {m : Metadata} {prev : Option Nat} {w n : Nat} {bs : Bits}
    (ok : RunSpec m.alphabet prev w n bs) :
    ∃ s, First (prices m) prev w n bs.length s := by
  cases ok with
  | @direct w bits small code =>
    obtain ⟨live,eq⟩ := active (m := m) code
    have enabled := (m.alphabet.encoding.mp code).1
    by_cases zero : w = 0
    · subst w
      have z : 0 < (prices m).small ∧ (prices m).small ≤ atIndex m 0 :=
        shortest (m := m) (js := [0,17]) (by simp) enabled
      refine ⟨{zeros := 1},?_⟩
      constructor <;> simp [Totals.bill,Totals.live] <;> omega
    · have d : 0 < (prices m).pos ∧ (prices m).pos ≤ atIndex m w := by
        simp only [prices,leaf]
        exact shortest (m := m) (i := w) (js := choices) ((domain w).mpr ⟨by omega,small⟩) enabled
      refine ⟨{direct := 1},?_⟩
      constructor <;> simp [Totals.bill,Totals.live] <;> omega
  | same prev code extra =>
    obtain ⟨live,eq⟩ := active (m := m) code
    obtain ⟨cap,rfl⟩ := field_iff.mp extra
    rw [List.length_append,low_length]
    refine ⟨{repeats := 1},?_⟩
    constructor <;> simp [Totals.bill,Totals.live,prices,prev] <;> omega
  | small code extra =>
    obtain ⟨live,eq⟩ := active (m := m) code
    obtain ⟨cap,rfl⟩ := field_iff.mp extra
    have z : 0 < (prices m).small ∧ (prices m).small ≤ atIndex m 17 :=
      shortest (m := m) (js := [0,17]) (by simp) ((m.alphabet.encoding.mp code).1)
    rw [List.length_append,low_length]
    refine ⟨{zeros := 1},?_⟩
    constructor <;> simp [Totals.bill,Totals.live] <;> omega
  | large code extra =>
    obtain ⟨live,eq⟩ := active (m := m) code
    obtain ⟨cap,rfl⟩ := field_iff.mp extra
    rw [List.length_append,low_length]
    refine ⟨{longs := 1},?_⟩
    constructor <;> simp [Totals.bill,Totals.live,prices] <;> omega

end RCompress.Deflate.Dynamic.Floor
