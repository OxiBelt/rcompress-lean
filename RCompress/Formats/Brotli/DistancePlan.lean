import RCompress.Formats.Brotli.Distance

namespace RCompress.Brotli.Encode
open Wire

structure Config where
  post : Fin 4 := 0
  direct : Fin 16 := 0
  deriving Repr, Inhabited, BEq, DecidableEq

def Config.params (mode : Config) : Distances :=
  ⟨mode.post.val,mode.direct.val * 2^mode.post.val,false⟩

structure Index where
  code : Nat
  extra : Nat
  deriving Repr, Inhabited, BEq, DecidableEq

def Index.tail (p : Distances) (i : Index) := low (p.bits i.code) i.extra

def Index.Valid (i : Index) (p : Distances) (r : Recent) (distance : Nat) :=
  p.allowed i.code ∧ i.extra < 2^p.bits i.code ∧
    p.resolve r i.code i.extra = distance ∧ 0 < distance

def numeric (p : Distances) (d : Nat) : Index :=
  let pair := p.inverse d
  ⟨pair.1,pair.2⟩

def ceiling (p : Distances) := p.direct + (2^(p.cap+2)-4)*p.scale

variable {p : Distances} {r : Recent} {d : Nat} {i : Index}

theorem extent (mode : Config) :
    64 ≤ mode.params.alphabet ∧ mode.params.alphabet ≤ 520 := by
  have a := mode.post.isLt
  have b := mode.direct.isLt
  have span := Nat.pow_le_pow_right (by decide : 0 < 2) (show mode.post.val ≤ 3 by omega)
  have pos := Nat.two_pow_pos mode.post.val
  have direct := Nat.mul_le_mul (show mode.direct.val ≤ 15 by omega) span
  simp only [Config.params,Distances.alphabet,Distances.afterDirect,Distances.scale,Distances.cap,
    Bool.false_eq_true,↓reduceIte]
  omega

theorem room (mode : Config) : 16777200 ≤ ceiling mode.params := by
  have size := Nat.two_pow_pos mode.post.val
  simp only [ceiling,Config.params,Distances.cap,Distances.scale,Bool.false_eq_true,↓reduceIte]
  omega

theorem tag_fits (bound : d ≤ ceiling p) : (p.inverse d).1 < p.alphabet := by
  rw [Distances.inverse]
  split
  next direct =>
    simp only [Distances.alphabet,Distances.afterDirect];omega
  next far =>
    let x := d-p.direct-1
    let top := x/p.scale+4
    let w := top.log2-1
    let g := 2*(w-1)+(top/2^w-2)
    have positive : 0 < p.scale := Nat.two_pow_pos _
    have small : x / p.scale < 2^(p.cap+2)-4 := by
      rw [Nat.div_lt_iff_lt_mul positive]
      unfold ceiling at bound
      unfold x;omega
    have room : 4 ≤ 2^(p.cap+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ p.cap+2 by omega)
    have hi : top < 2^(p.cap+2) := by unfold top;omega
    have minimum : 4 ≤ top := Nat.le_add_left ..
    have exponent := (Nat.log2_lt (by omega : top ≠ 0)).mpr hi
    obtain ⟨_,_,shape⟩ := Distances.high_bounds minimum
    change top/2^w < 4 at shape
    have groups : g < 2*p.cap := by unfold g;unfold w at *;omega
    have fence := Nat.mul_le_mul_left p.scale (show g+1 ≤ 2*p.cap from groups)
    rw [Nat.mul_succ,Nat.mul_comm p.scale (2*p.cap)] at fence
    have tail := Nat.mod_lt x positive
    change p.afterDirect+(x%p.scale + p.scale*g) < p.afterDirect+2*p.cap*p.scale
    omega

theorem numeric_ok (regular : p.large = false) (pos : 0 < d) (high : d ≤ ceiling p) (r : Recent) :
    (numeric p d).Valid p r d ∧ 16 ≤ (numeric p d).code := by
  obtain ⟨lo,fit,exact⟩ := p.inverse_extra r pos
  exact ⟨⟨⟨tag_fits high,.inl regular⟩,fit,exact,pos⟩,lo⟩

theorem Index.read (ok : i.Valid p r d) (rest : Bits) :
    (p.distance r i.code).run (i.tail p ++ rest) = some (d,rest) := by
  obtain ⟨inside,safe,eq,pos⟩ := ok
  simp [Distances.distance,inside,Index.tail,readLow_emit safe,eq,pos]

theorem Index.short (ok : i.Valid p r d) (small : i.code < 16) :
    p.bits i.code = 0 ∧ i.extra = 0 ∧ r.short i.code = d := by
  have span : i.code < p.afterDirect := by unfold Distances.afterDirect;omega
  obtain ⟨_,fit,eq,_⟩ := ok
  simp [Distances.bits,span,Distances.resolve,small] at fit eq ⊢
  exact ⟨by omega,eq⟩

end RCompress.Brotli.Encode
