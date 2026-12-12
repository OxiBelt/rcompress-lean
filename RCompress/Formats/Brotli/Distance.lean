import RCompress.Formats.Brotli.Lengths

namespace RCompress.Brotli
open Wire

structure Recent where
  last : Nat := 4
  second : Nat := 11
  third : Nat := 15
  fourth : Nat := 16
  deriving DecidableEq, Repr, BEq

def Recent.short (r : Recent) (code : Nat) :=
  match code with
  | 0 => r.last
  | 1 => r.second
  | 2 => r.third
  | 3 => r.fourth
  | k =>
    let basis := if k < 10 then r.last else r.second
    let delta := (k-4)%6/2+1
    if k%2 = 0 then basis-delta else basis+delta

def Recent.record (r : Recent) (symbol distance : Nat) : Recent :=
  if symbol = 0 then r else ⟨distance,r.last,r.second,r.third⟩

structure Distances where
  postBits : Nat
  direct : Nat
  large : Bool
  deriving Repr, BEq, DecidableEq

namespace Distances

def scale (p : Distances) := 2^p.postBits
def afterDirect (p : Distances) := 16+p.direct
def cap (p : Distances) := if p.large then 62 else 24
def alphabet (p : Distances) := p.afterDirect + 2*p.cap*p.scale

def row (p : Distances) (code : Nat) := (code-p.afterDirect) / p.scale
def bits (p : Distances) (code : Nat) :=
  if code < p.afterDirect then 0 else p.row code / 2 + 1

def fromExtra (p : Distances) (code extra : Nat) :=
  let hi := p.row code
  let lo := (code - p.afterDirect) % p.scale
  let base := (2 + hi%2) * 2^(p.bits code) - 4
  (base + extra)*p.scale + lo + p.direct + 1

def resolve (p : Distances) (r : Recent) (code extra : Nat) :=
  if code < 16 then r.short code
  else if code < p.afterDirect then code-15
  else p.fromExtra code extra

/-- RFC 9841 limits the maximum representable value of the active
    symbol, before the actual extra bits are known. -/
def allowed (p : Distances) (code : Nat) :=
  code < p.alphabet ∧ (p.large = false ∨ code < p.afterDirect ∨
    p.fromExtra code (2^(p.bits code)-1) ≤ 2^63-4)

instance (p : Distances) (code : Nat) : Decidable (p.allowed code) := by
  unfold allowed
  infer_instance

def distance (p : Distances) (r : Recent) (code : Nat) : Grammar Nat := do
  if p.allowed code then
    let x ← Grammar.field (p.bits code)
    let d := p.resolve r code x
    if 0 < d then pure d else Grammar.reject
  else Grammar.reject

/-- Quotient of the high portion recovers the selector bit of a band. -/
def inverse (p : Distances) (d : Nat) : Nat × Nat :=
  if d ≤ p.direct then (15+d,0)
  else
    let x := d-p.direct-1
    let high := x/p.scale + 4
    let width := high.log2-1
    let group := 2*(width-1) + (high/2^width - 2)
    (p.afterDirect + (x%p.scale + p.scale*group), high%2^width)

theorem high_bounds {high : Nat} (lo : 4 ≤ high) :
    let w := high.log2 - 1
    0 < w ∧ 2 ≤ high / 2^w ∧ high / 2^w < 4 := by
  have low : 2 ≤ high.log2 := (Nat.le_log2 (by omega)).mpr lo
  have power := Nat.log2_self_le (n := high) (by omega)
  have top := Nat.lt_log2_self (n := high)
  let w := high.log2 - 1
  have e : high.log2 = w+1 := by unfold w; omega
  rw [e,Nat.pow_succ] at power
  rw [e,Nat.pow_succ 2 (w+1),Nat.pow_succ 2 w] at top
  change 0 < w ∧ 2 ≤ high/2^w ∧ high/2^w < 4
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  omega

theorem inverse_extra (p : Distances) (r : Recent) {d : Nat} (pos : 0 < d) :
    let c := p.inverse d
    16 ≤ c.1 ∧ c.2 < 2^(p.bits c.1) ∧ p.resolve r c.1 c.2 = d := by
  unfold inverse
  split
  next direct =>
    simp only [bits,resolve,afterDirect,show ¬15+d < 16 by omega,
      show 15+d < 16+p.direct by omega,↓reduceIte]
    omega
  next far =>
    let x := d-p.direct-1
    let top := x/p.scale + 4
    let w := top.log2-1
    let g := 2*(w-1) + (top/2^w-2)
    let k := p.afterDirect + (x%p.scale + p.scale*g)
    have span : 0 < p.scale := Nat.two_pow_pos _
    have lo : 4 ≤ top := Nat.le_add_left ..
    obtain ⟨hw,h1,h2⟩ := high_bounds lo
    change 0 < w at hw
    change 2 ≤ top/2^w at h1
    change top/2^w < 4 at h2
    have valid : p.afterDirect ≤ k := Nat.le_add_right ..
    have tag : 16 ≤ k := Nat.le_trans (Nat.le_add_right ..) valid
    have rowEq : p.row k = g := by
      rw [row, show k-p.afterDirect = x%p.scale+p.scale*g by unfold k; omega,
        Nat.add_mul_div_left _ _ span, Nat.div_eq_of_lt (Nat.mod_lt _ span),Nat.zero_add]
    have width : p.bits k = w := by
      rw [bits,ite_eq_right (Nat.not_lt.mpr valid),rowEq]
      unfold g; omega
    have sign : 2 + g%2 = top/2^w := by unfold g;omega
    change 16 ≤ k ∧ top%2^w < 2^(p.bits k) ∧ p.resolve r k (top%2^w) = d
    refine ⟨tag, by rw [width]; exact Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
    rw [resolve,ite_eq_right (Nat.not_lt.mpr tag),ite_eq_right (Nat.not_lt.mpr valid),
      fromExtra]
    simp only [rowEq,sign,width]
    have recover : top/2^w * 2^w - 4 + top%2^w = x/p.scale := by
      have mul := Nat.div_add_mod top (2^w)
      have min := Nat.mul_le_mul_right (2^w) h1
      have two := Nat.pow_le_pow_right (by decide : 0 < 2) hw
      rw [Nat.mul_comm (2^w)] at mul
      unfold top at *
      omega
    have rem : (k-p.afterDirect)%p.scale = x%p.scale := by
      rw [show k-p.afterDirect = x%p.scale+p.scale*g by unfold k;omega,
        Nat.add_mul_mod_self_left,Nat.mod_mod]
    rw [recover,rem,Nat.mul_comm (x/p.scale),Nat.div_add_mod]
    unfold x; omega

theorem inverse_read (p : Distances) (r : Recent) {d : Nat} (pos : 0 < d)
    (legal : p.allowed (p.inverse d).1) (tail : Bits) :
    let c := p.inverse d
    (p.distance r c.1).run (low (p.bits c.1) c.2 ++ tail) = some (d,tail) := by
  obtain ⟨_,fit,eq⟩ := p.inverse_extra r pos
  simp only [distance,legal,↓reduceIte,Grammar.run_bind,Grammar.run_field,
    readLow_emit fit,Option.bind_some,eq,pos,Grammar.run_pure]

theorem bit_limit (p : Distances) {code : Nat} (ok : p.allowed code) : p.bits code ≤ p.cap := by
  have bound := ok.1
  unfold alphabet at bound
  unfold bits
  split
  · exact Nat.zero_le _
  next hi =>
    have less : p.row code < 2*p.cap :=
      (Nat.div_lt_iff_lt_mul (show 0 < p.scale from Nat.two_pow_pos _)).mpr (by omega)
    omega

end Distances
end RCompress.Brotli
