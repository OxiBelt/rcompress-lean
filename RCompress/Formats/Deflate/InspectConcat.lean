import RCompress.Formats.Deflate.InspectBoth

namespace RCompress.Deflate.Inspect

def pair (a : Nat) : Adler.Pair := ⟨a%65536,a/65536⟩

theorem unpack (xs : Bytes) : pair (Adler.digest xs) = Adler.run Adler.start xs := by
  have low := (Adler.reduced xs).1
  unfold Adler.modulus at low
  rw [pair,Adler.digest,Adler.value,Adler.Pair.mk.injEq]
  constructor <;> omega

namespace Sums
open Adler

def append (s t : Pair) (n : Nat) :=
  reduce ⟨s.a + difference t.a 1, s.b+t.b+n%modulus*difference s.a 1⟩

theorem inject (x : Nat) : (1+difference (x%modulus) 1)%modulus = x%modulus := by
  unfold difference modulus;split <;> omega

theorem offset (x b c n : Nat) :
    (b%modulus+(c+n)%modulus+n%modulus*difference (x%modulus) 1)%modulus =
      (b+c+n*x)%modulus := by
  rw [← Nat.mod_add_mod,Nat.mod_add_mod b,Nat.add_mod_mod,Nat.mod_add_mod,
    ← Nat.add_mod_mod,Nat.mod_mul_mod,Nat.add_mod_mod]
  have eq : b+(c+n)+n*difference (x%modulus) 1 =
      b+c+n*(1+difference (x%modulus) 1) := by grind
  rw [eq,← Nat.add_mod_mod,← Nat.mul_mod_mod,inject,Nat.mul_mod_mod,Nat.add_mod_mod]

theorem combine (xs ys : Bytes) :
    append (run start xs) (run start ys) ys.length = run start (xs++ys) := by
  have e (s : Bytes) : run start s = reduce (Adler.raw start s) := (defer start _).symm
  rw [e,e ys,e (xs++ys),raw_append,combine_raw start ys,combine_raw (Adler.raw start xs)]
  have sub (x : Nat) : difference ((1+x)%modulus) 1 = x%modulus := after 1 x
  simp only [append,reduce,Adler.combine,start,Nat.zero_add,Nat.mul_one,sub,
    Nat.mod_add_mod,Nat.add_mod_mod,offset]

end Sums

def crcJoin (a b n : Nat) :=
  (CRC.jump n (BitVec.ofNat 32 a) ^^^ BitVec.ofNat 32 b).toNat

theorem crc_join (xs ys : Bytes) :
    crcJoin (CRC.digest xs) (CRC.digest ys) ys.length = CRC.digest (xs++ys) := by
  have eq := CRC.stepDelta (CRC.run CRC.init xs) CRC.init ys
  rw [crcJoin,CRC.digest,CRC.digest,CRC.digest,CRC.append]
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,eq,BitVec.xor_assoc]
  rw [BitVec.xor_comm (CRC.jump ..),BitVec.xor_assoc,BitVec.xor_comm CRC.init]

def Data.plus (a b : Data) : Data :=
  ⟨a.length+b.length,crcJoin a.crc b.crc b.length,
    Adler.value (Sums.append (pair a.adler) (pair b.adler) b.length)⟩

theorem adds (xs ys : Bytes) : (data xs).plus (data ys) = data (xs++ys) := by
  simp only [Data.plus,data,List.length_append,crc_join,unpack,Sums.combine]
  rfl

end RCompress.Deflate.Inspect
