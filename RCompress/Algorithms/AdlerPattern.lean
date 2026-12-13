import RCompress.Algorithms.AdlerOmit
import RCompress.Algorithms.OctetLift

namespace RCompress.Adler.Recover

/-- Each position is a backward index. The middle offset is measured
    from the smallest index. -/
inductive Pattern where
  | plain
  | single (j : Nat)
  | adjacent (j : Nat)
  | wide (j i : Nat)
  deriving Inhabited, DecidableEq, Repr, BEq

def Pattern.positions : Pattern → List Nat
  | .plain => []
  | .single j => [j]
  | .adjacent j => [j,j+1]
  | .wide j i => [j,j+i,j+256]

def Pattern.OK (p : Pattern) (n : Nat) :=
  match p with
  | .plain => True
  | .single j => j < n
  | .adjacent j => j+1 < n
  | .wide j i => j+256 < n ∧ i < 256 ∧ i%2 = 1

def Pattern.mask (p : Pattern) (h : Bytes) := p.positions.foldl zeroAt h

def general (h : Bytes) (j i id : Nat) :=
  let m := missing h id
  let (x,y,z) := unpack (j+1) i m.a m.b
  put (put (put h (j+256) (UInt8.ofNat z)) (j+i) (UInt8.ofNat y)) j (UInt8.ofNat x)

def Pattern.patch (p : Pattern) (h : Bytes) (id : Nat) :=
  match p with
  | .plain => h
  | .single j => put h j (UInt8.ofNat (missing h id).a)
  | .adjacent j =>
    let m := missing h id
    let (x,y,_) := digits (j+1) m.a m.b
    put (put h (j+1) (UInt8.ofNat y)) j (UInt8.ofNat x)
  | .wide j i => if i = 1 then triple h j id else general h j i id

variable {h : Bytes} {j i : Nat}

theorem mask_len (p : Pattern) (h : Bytes) : (p.mask h).length = h.length := by
  cases p <;> simp [Pattern.mask,Pattern.positions]

theorem one (fit : j < h.length) :
    (Pattern.single j).patch ((Pattern.single j).mask h) (digest h) = h := by
  have bound : (peek h j).toNat < modulus :=
    Nat.lt_trans (peek h j).toNat_lt (by decide)
  simp only [Pattern.patch,Pattern.mask,Pattern.positions,List.foldl_cons,List.foldl_nil,
    change (point fit),reduce,addend,Nat.mod_eq_of_lt bound,UInt8.ofNat_toNat,returned fit]

theorem two (fit : j+1 < h.length) :
    (Pattern.adjacent j).patch ((Pattern.adjacent j).mask h) (digest h) = h := by
  have l : j < h.length := by omega
  have k : j+1 < (zeroAt h j).length := by simpa
  have y : peek (zeroAt h j) (j+1) = peek h (j+1) := different l fit (by omega)
  have eq : raw start h = plus (raw start (zeroAt (zeroAt h j) (j+1)))
      (plus (addend j (peek h j)) (addend (j+1) (peek h (j+1)))) := by
    rw [point l,point k,y]
    simp only [plus]
    congr 1 <;> omega
  have e := exact (j+1) (peek h j).toNat_lt (peek h (j+1)).toNat_lt (by decide : 0 < 256)
  simp only [Nat.add_zero,Nat.mul_zero] at e
  simp only [Pattern.patch,Pattern.mask,Pattern.positions,List.foldl_cons,List.foldl_nil,
    change eq,reduce,plus,addend,e,UInt8.ofNat_toNat]
  rw [← y,returned k,returned l]

end RCompress.Adler.Recover
