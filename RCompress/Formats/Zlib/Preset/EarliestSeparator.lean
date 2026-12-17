import RCompress.Formats.Zlib.Preset.WindowClass

namespace RCompress.Zlib.Preset
open Wire LZ

def Comparison.first (a : Comparison) (w k : Nat) : Option Nat :=
  if a.sameId then
    if a.equalSlots < w ∧ 3 ≤ k then some (probe a.equalSlots).length else none
  else some 2

theorem says (a : Comparison) {w : Nat} (valid : w ≤ 32768) (b k : Nat) :
    a.allows w b k ↔ ∀ cost, a.first w k = some cost → b < cost := by
  rw [Comparison.allows,Comparison.first]
  cases state : a.sameId with
  | false => simp
  | true =>
    simp only [Bool.true_and,Bool.or_eq_true,decide_eq_true_eq,↓reduceIte]
    split
    next hit =>
      have cap : a.equalSlots < 32768 := by omega
      have le := fits cap b
      have lo := (length cap).1
      simp only [Option.some.injEq,forall_eq']
      rw [need,ite_eq_right (by omega : ¬ k < 3),reach]
      omega
    next miss =>
      have hi := windowSubset w b k
      have ok : need w b k ≤ a.equalSlots := by
        by_cases short : k < 3
        · simp [need,short]
        · omega
      simp [ok]

variable {m : Header} {d e : Bytes} {k b : Nat}

theorem least (valid : m.Valid) (on : m.preset) :
    Compatible m b k d e ↔
      ∀ cost, (compare d e).first m.window k = some cost → b < cost :=
  (applies valid on).symm.trans (says _ (window valid) b k)

theorem costBounds {a : Comparison} {w k cost : Nat} (small : w ≤ 32768)
    (got : a.first w k = some cost) : 2 ≤ cost ∧ cost ≤ 5 := by
  rw [Comparison.first] at got
  split at got
  · split at got
    next yes =>
      cases got
      have h := length (show a.equalSlots < 32768 by omega)
      omega
    next => contradiction
  · cases got;decide

theorem prior {cost : Nat} (valid : m.Valid) (on : m.preset)
    (got : (compare d e).first m.window k = some cost)
    (body : Bytes) (low : (m.bytes++body).length < cost+10) :
    Zlib.decode (some d) k (m.bytes++body) = Zlib.decode (some e) k (m.bytes++body) := by
  have h := costBounds (window valid) got
  have before : Compatible m (cost-1) k d e := by
    rw [least valid on]
    intro j hit
    rw [got] at hit
    cases hit;omega
  apply before
  simp [Header.bytes] at low
  omega

end RCompress.Zlib.Preset
