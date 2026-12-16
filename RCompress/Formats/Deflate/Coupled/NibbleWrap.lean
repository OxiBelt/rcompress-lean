import RCompress.Formats.Deflate.Coupled.WindowStudy

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def readZ (mode : Probe.Mode) (supplied : Option Bytes) (k : Nat)
    (xs : Bytes) : Option (Bytes × Bytes) := do
  let (h,r) ← Zlib.Header.read xs
  let (history,r) ← Zlib.readSeed supplied h.preset r
  let (out,r) ← read mode h.window history k r
  let (sum,tail) ← readBig 4 r
  if sum = Adler.checksum out then some (out,tail) else none

def zlib (mode : Probe.Mode) (preset : Option Bytes) (k : Nat) (xs : Bytes) : Option Bytes := do
  let (out,tail) ← readZ mode preset k xs
  if tail = [] then some out else none

def memberFast (mode : Probe.Mode) (k : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (_,stream) ← Gzip.readHeader xs
  let (out,r) ← read mode 32768 [] k stream
  let (crc,r) ← readLittle 4 r
  let (size,tail) ← readLittle 4 r
  if crc = CRC.digest4 out ∧ size = Gzip.isize out then some (out,tail) else none

def members (mode : Probe.Mode) (k : Nat) : Nat → Bytes → Option Bytes
  | 0, xs => if xs = [] then some [] else none
  | n+1, xs => do
    if xs = [] then some [] else
      let (a,tail) ← memberFast mode k xs
      let b ← members mode (k-a.length) n tail
      return a ++ b

def gzip (mode : Probe.Mode) (k : Nat) (xs : Bytes) :=
  if xs = [] then none else members mode k (xs.length/18) xs

theorem zread_eq (mode : Probe.Mode) (d : Option Bytes) (k : Nat) (xs : Bytes) :
    readZ mode d k xs = Zlib.read d k xs := by
  simp only [readZ,read_exact,Zlib.read]

theorem zlib_eq (mode : Probe.Mode) (d : Option Bytes) (k : Nat) (xs : Bytes) :
    zlib mode d k xs = Zlib.decode d k xs := by
  rw [zlib,zread_eq]
  rfl

theorem member_eq (mode : Probe.Mode) (k : Nat) (xs : Bytes) :
    memberFast mode k xs = Gzip.readMember k xs := by
  simp only [memberFast,read_exact,Gzip.readMember]

theorem members_eq (mode : Probe.Mode) (k n : Nat) (xs : Bytes) :
    members mode k n xs = Gzip.readMany k n xs := by
  induction n generalizing k xs with
  | zero => rfl
  | succ n ih => simp only [members,Gzip.readMany,member_eq,ih]

theorem gzip_eq (mode : Probe.Mode) (k : Nat) (xs : Bytes) :
    gzip mode k xs = Gzip.decode k xs := by
  rw [gzip,members_eq]
  rfl

end RCompress.Deflate.Coupled.Nibble
