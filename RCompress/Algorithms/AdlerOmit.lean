import RCompress.Algorithms.AdlerSpot
import RCompress.Algorithms.TripleResidue

namespace RCompress.Adler.Recover

def readPair (id : Nat) := Pair.mk (id%65536) (id/65536)

def missing (h : Bytes) (id : Nat) := diff (run start h) (readPair id)

theorem decode (h : Bytes) : readPair (digest h) = run start h := by
  have low := (reduced h).1
  unfold modulus at low
  rw [readPair,digest,value,Pair.mk.injEq]
  constructor <;> omega

theorem change {h masked : Bytes} {gap : Pair}
    (eq : raw start h = plus (raw start masked) gap) :
    missing masked (digest h) = reduce gap := by
  have val (h : Bytes) : run start h = reduce (raw start h) := (defer start _).symm
  rw [missing,decode,val,val h,eq]
  simp only [plus,diff,reduce,after]

def eraseThree (h : Bytes) (j : Nat) :=
  zeroAt (zeroAt (zeroAt h j) (j+1)) (j+256)

def triple (h : Bytes) (j id : Nat) :=
  let m := missing h id
  let (x,y,z) := digits (j+1) m.a m.b
  put (put (put h (j+256) (UInt8.ofNat z)) (j+1) (UInt8.ofNat y)) j (UInt8.ofNat x)

variable {j : Nat} {h : Bytes}

theorem contribution (fit : j+256 < h.length) :
    raw start h = plus (raw start (eraseThree h j))
      (plus (plus (addend j (peek h j)) (addend (j+1) (peek h (j+1))))
        (addend (j+256) (peek h (j+256)))) := by
  have a : j < h.length := by omega
  have b : j+1 < (zeroAt h j).length := by rw [zero_size];omega
  have c : j+256 < (zeroAt (zeroAt h j) (j+1)).length := by simpa
  rw [point a,point b,point c]
  have y : peek (zeroAt h j) (j+1) = peek h (j+1) := different a (by omega) (by omega)
  have z : peek (zeroAt (zeroAt h j) (j+1)) (j+256) = peek h (j+256) :=
    (different b (by simpa) (by omega)).trans (different a fit (by omega))
  rw [y,z,eraseThree]
  simp only [plus]
  congr 1 <;> omega

theorem restoreThree (fit : j+256 < h.length) :
    triple (eraseThree h j) j (digest h) = h := by
  have a : j < h.length := by omega
  have b : j+1 < (zeroAt h j).length := by rw [zero_size];omega
  have c : j+256 < (zeroAt (zeroAt h j) (j+1)).length := by simpa
  have y : peek (zeroAt h j) (j+1) = peek h (j+1) := different a (by omega) (by omega)
  have z : peek (zeroAt (zeroAt h j) (j+1)) (j+256) = peek h (j+256) :=
    (different b (by simpa) (by omega)).trans (different a fit (by omega))
  have e := exact (j+1) (peek h j).toNat_lt (peek h (j+1)).toNat_lt (peek h (j+256)).toNat_lt
  simp only [triple,change (contribution fit),reduce,plus,addend,
    show j+256+1 = j+1+256 by omega,e,UInt8.ofNat_toNat]
  rw [eraseThree,← z,returned c,← y,returned b,returned a]

end RCompress.Adler.Recover
