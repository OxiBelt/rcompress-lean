import RCompress.Algorithms.CRCProjection
import RCompress.Core.Numbering
import RCompress.Formats.Gzip.Member
import Std.Data.HashSet.Basic

namespace RCompress.CRC.Header

def digits : Nat → Word → Bytes
  | 0,_ => []
  | n+1,x => UInt8.ofNat x.toNat :: digits n (x >>> 8)

theorem length (n : Nat) (s : Word) : (digits n s).length = n := by
  induction n generalizing s <;> simp [digits, *]

theorem first (x : Word) : byte (UInt8.ofNat x.toNat) = lowWord 8 x := by
  rw [byte,UInt8.toNat_ofNat',lowWord]

theorem digits_eq (n : Nat) (x : Word) :
    assemble (digits n x) = lowWord (8*n) x := by
  induction n generalizing x with
  | zero => simp [assemble,digits,lowWord,Nat.mod_one]
  | succ n ih =>
    rw [digits,assemble,first,ih,Nat.mul_succ]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [low_bit,BitVec.getLsbD_xor,low_bit,BitVec.getLsbD_shiftLeft,
      low_bit,BitVec.getLsbD_ushiftRight]
    by_cases early : i < 8
    · simp [early,show i < 8*n+8 by omega]
    · simp [early,show 8+(i-8) = i by omega,show i-8 < 8*n ↔ i < 8*n+8 by omega,hi]

theorem four (s : Word) : assemble (digits 4 s) = s := by
  rw [digits_eq,lowWord,show 8*4 = 32 by rfl,Nat.mod_eq_of_lt s.isLt]
  simp

def before (xs : Bytes) (target : Word) :=
  unticks (8*xs.length) (target ^^^ run 0#32 xs)

theorem recovers (xs : Bytes) (target : Word) :
    run (before xs target) xs = target := by
  have eq := combine (before xs target) [] xs
  change run (before xs target) xs =
    ticks (8*xs.length) (before xs target) ^^^ run 0#32 xs at eq
  rw [eq,before,forwardsMany,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

theorem reverse (s : Word) (xs : Bytes) : before xs (run s xs) = s := by
  have eq := combine s [] xs
  change run s xs = ticks (8*xs.length) s ^^^ run 0#32 xs at eq
  rw [eq,before,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,rewind]

/-- Reach an arbitrary partial header state by choosing four unconstrained
    octets between fixed wire fields. -/
def bridge (head tail : Bytes) (target : Word) :=
  digits 4 (run init head ^^^ unticks 32 (before tail target))

theorem reached (head tail : Bytes) (target : Word) :
    run init (head ++ bridge head tail target ++ tail) = target := by
  rw [append,append,bridge,packedEq _ (digits 4 _) (by rw [length];exact Nat.le_refl _),
    four,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,length,
    show 8*4 = 32 by rfl,forwardsMany,recovers]

end RCompress.CRC.Header

namespace RCompress.CRC.Header
open Wire

/-- What the final FHCRC field reveals. -/
def tag (s : Word) := (s ^^^ init).toNat % 65536
def field (s : Word) := little 2 (tag s)

theorem tag_lt (s : Word) : tag s < 65536 := Nat.mod_lt _ (by decide)

theorem field_eq {x y : Word} : field x = field y ↔ tag x = tag y := by
  refine ⟨fun same => ?_,fun same => by rw [field,field,same]⟩
  have l : LEField 2 (tag x) (field x) := leField_iff.mpr ⟨tag_lt _,rfl⟩
  have r : LEField 2 (tag y) (field y) := leField_iff.mpr ⟨tag_lt _,rfl⟩
  rw [same] at l
  exact l.2.symm.trans r.2

theorem halves (s : Word) :
    lowWord 16 s ^^^ ((s >>> 16) <<< 16) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor,low_bit,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  by_cases first : i < 16
  · simp [first]
  · simp [first,hi,show 16+(i-16) = i by omega]

theorem narrow (s : Word) : lowWord 16 (s >>> 16) = s >>> 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [low_bit,BitVec.getLsbD_ushiftRight]
  by_cases first : i < 16
  · simp [first]
  · rw [BitVec.getLsbD_of_ge s _ (by omega)]
    simp

def combineHalves (first later : Word) :=
  first ^^^ ((later ^^^ lowWord 16 (ticks 16 first)) <<< 16)

theorem exact_halves (x : Word) :
    combineHalves (lowWord 16 x) (lowWord 16 (ticks 16 x)) = x := by
  unfold combineHalves
  rw [separate x 16,Project.low_linear,narrow,BitVec.xor_assoc,BitVec.xor_self,
    BitVec.xor_zero,halves]

def syndrome (message : Bytes) (result : Nat) :=
  BitVec.ofNat 32 result ^^^ lowWord 16 (run 0#32 message ^^^ init)

theorem clean (s : Word) (xs : Bytes) :
    syndrome xs (tag (run s xs)) = lowWord 16 (ticks (8*xs.length) s) := by
  have eq := combine s [] xs
  change run s xs = ticks (8*xs.length) s ^^^ run 0#32 xs at eq
  change lowWord 16 (run s xs ^^^ init) ^^^ _ = _
  rw [eq,BitVec.xor_assoc,Project.low_linear,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

/-- The continuations may contain different data. Their lengths
    differ by two bytes. -/
def resolve (xs ys : Bytes) (first later : Nat) :=
  unticks (8*xs.length) (combineHalves (syndrome xs first) (syndrome ys later))

theorem recovery (s : Word) {xs ys : Bytes} (size : ys.length = xs.length+2) :
    resolve xs ys (tag (run s xs)) (tag (run s ys)) = s := by
  rw [resolve,clean,clean,size,show 8*(xs.length+2) = 16+8*xs.length by omega,
    ticks_add 16,exact_halves,rewind]

theorem distinguish {s t : Word} {xs ys : Bytes} (size : ys.length = xs.length+2)
    (one : field (run s xs) = field (run t xs)) (two : field (run s ys) = field (run t ys)) :
    s = t := by
  exact (recovery s size).symm.trans (by rw [field_eq.mp one,field_eq.mp two,recovery t size])

end RCompress.CRC.Header

namespace RCompress.CRC.Header

variable {x y : Word} {k : Nat} {xs ys : Bytes}

theorem low_iff : lowWord k x = lowWord k y ↔
    ∀ i < k, x.getLsbD i = y.getLsbD i := by
  constructor
  · intro eq i lt
    have bit := congrArg (fun z : Word => z.getLsbD i) eq
    simpa only [low_bit,lt,decide_true,Bool.true_and] using bit
  · intro bits
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [low_bit,low_bit]
    by_cases lt : i < k
    · rw [bits _ lt]
    · simp [lt]

theorem cancel {x y c : Word} : x ^^^ c = y ^^^ c ↔ x = y := by
  refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
  have e := congrArg (· ^^^ c) eq
  simpa only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] using e

theorem observe_iff :
    field (run x xs) = field (run y xs) ↔
    lowWord 16 (ticks (8*xs.length) x) = lowWord 16 (ticks (8*xs.length) y) := by
  rw [field_eq,← clean,← clean,syndrome,syndrome,cancel]
  constructor
  · intro eq;rw [eq]
  · intro eq
    have a := tag_lt (run x xs)
    have b := tag_lt (run y xs)
    have same := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at same
    exact same

/-- Two 16-bit projections k feedback steps apart expose the
    first 16+k bits when k is at most 16. -/
theorem span (le : k ≤ 16) :
    lowWord 16 x = lowWord 16 y ∧ lowWord 16 (ticks k x) = lowWord 16 (ticks k y) ↔
    lowWord (16+k) x = lowWord (16+k) y := by
  have move (first : lowWord 16 x = lowWord 16 y) :
      lowWord 16 (ticks k x) = lowWord 16 (ticks k y) ↔
      lowWord 16 (x >>> k) = lowWord 16 (y >>> k) := by
    have h : lowWord k x = lowWord k y :=
      low_iff.mpr (fun i lt => low_iff.mp first i (by omega))
    rw [separate x k,separate y k,h,Project.low_linear,Project.low_linear,cancel]
  constructor
  · rintro ⟨one,two⟩
    have last := low_iff.mp ((move one).mp two)
    apply low_iff.mpr
    intro i lt
    by_cases lo : i < 16
    · exact low_iff.mp one _ lo
    · have eq := last (i-k) (by omega)
      rwa [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight,
        Nat.add_sub_of_le (by omega : k ≤ i)] at eq
  · intro full
    have both := low_iff.mp full
    have one : lowWord 16 x = lowWord 16 y := low_iff.mpr (fun i lt => both _ (by omega))
    refine ⟨one,(move one).mpr (low_iff.mpr ?_)⟩
    intro i lt
    rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight]
    exact both _ (by omega)

theorem pair_iff (len : ys.length = xs.length + k) (le : k ≤ 2) :
    field (run x xs) = field (run y xs) ∧ field (run x ys) = field (run y ys) ↔
    lowWord (16+8*k) (ticks (8*xs.length) x) = lowWord (16+8*k) (ticks (8*xs.length) y) := by
  rw [observe_iff,observe_iff,len,show 8*(xs.length+k) = 8*k+8*xs.length by omega,
    ticks_add (8*k),ticks_add (8*k)]
  exact span (by omega)

end RCompress.CRC.Header

namespace RCompress.CRC.Header

def key (xs : Bytes) (k : Nat) (x : Word) :=
  BitVec.ofNat (16+8*k) (ticks (8*xs.length) x).toNat

def exampleOf (xs : Bytes) (k : Nat) (a : BitVec (16+8*k)) :=
  unticks (8*xs.length) (BitVec.ofNat 32 a.toNat)

variable {xs ys : Bytes} {k : Nat} {x y : Word}

theorem represents (le : k ≤ 2) (xs : Bytes) (a : BitVec (16+8*k)) :
    key xs k (exampleOf xs k a) = a := by
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16+8*k ≤ 32)
  rw [key,exampleOf,forwardsMany,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le a.isLt small),BitVec.ofNat_toNat]
  simp

theorem key_iff (len : ys.length = xs.length + k) (le : k ≤ 2) :
    key xs k x = key xs k y ↔
      field (run x xs) = field (run y xs) ∧ field (run x ys) = field (run y ys) := by
  have compact (z : Word) :
      (lowWord (16+8*k) z).toNat = z.toNat % 2^(16+8*k) := by
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16+8*k ≤ 32)
    rw [lowWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) small)]
  rw [pair_iff len le]
  have equivalence {n : Nat} (a b : BitVec n) : a = b ↔ a.toNat = b.toNat :=
    ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  rw [equivalence (key ..),equivalence (lowWord ..),compact,compact,key,key,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]

theorem minimum (len : ys.length = xs.length + k) (le : k ≤ 2)
    {n : Nat} (store : Word → BitVec n) (valid : ∀ s t, store s = store t →
      field (run s xs) = field (run t xs) ∧ field (run s ys) = field (run t ys)) :
    16+8*k ≤ n := by
  have one (x y : BitVec (16+8*k))
      (eq : (store (exampleOf xs k x)).toNat = (store (exampleOf xs k y)).toNat) : x = y := by
    have matchKey := (key_iff len le).mpr (valid _ _ (BitVec.eq_of_toNat_eq eq))
    rwa [represents le,represents le] at matchKey
  have need : 2^(16+8*k) ≤ 2^n :=
    (Numbering.word (16+8*k)).minimum _ one _ (fun i => (store (exampleOf xs k i)).isLt)
  by_cases short : n < 16+8*k
  · have power := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ 16+8*k from short)
    have nz := Nat.two_pow_pos n
    rw [Nat.pow_succ] at power;omega
  · omega

theorem one_byte_trap :
    let a := 0#32
    let b := 0x01000000#32
    a ≠ b ∧ field a = field b ∧
    field (run a [1]) = field (run b [1]) ∧
    field (run a [1,1]) ≠ field (run b [1,1]) := by decide +kernel

end RCompress.CRC.Header

namespace RCompress.Gzip.Resume
open Wire

/-- A point inside FEXTRA with a required name and possibly
    a comment. n is the remaining opaque byte count. A complete
    subfield header can precede the checkpoint. -/
structure Point where
  n : Fin 65536
  comment : Bool
  state : CRC.Word
  deriving Repr, DecidableEq, BEq

namespace Point

def flags (p : Point) : UInt8 := if p.comment then 30 else 14

def first (p : Point) : Bytes := [31,139,8,p.flags]

def part (p : Point) :=
  if p.n.val+4 < 65536 then [65,112] ++ little 2 p.n.val else []

def extent (p : Point) := p.part.length + p.n.val

theorem extent_lt (p : Point) : p.extent < 65536 := by
  unfold extent part
  split <;> simp <;> omega

def after (p : Point) : Bytes := [0,255] ++ little 2 p.extent ++ p.part

def timeBytes (p : Point) := CRC.Header.bridge p.first p.after p.state

def base (p : Point) : Base :=
  ⟨p.flags,value (unpack p.timeBytes),0,255⟩

def opening (p : Point) := p.first ++ p.timeBytes ++ p.after

theorem time_size (p : Point) : p.timeBytes.length = 4 := CRC.Header.length ..

theorem time (p : Point) :
    p.base.time < 2^32 ∧ p.timeBytes = little 4 p.base.time :=
  leField_iff.mp ⟨time_size p,rfl⟩

theorem legal (p : Point) : p.base.Valid :=
  ⟨by simp [base,flags];split <;> decide,(time p).1⟩

theorem image (p : Point) :
    p.opening = p.base.bytes ++ (little 2 p.extent ++ p.part) := by
  rw [opening,(time p).2]
  simp [first,after,base,Base.bytes]

theorem reached (p : Point) : CRC.run CRC.init p.opening = p.state := CRC.Header.reached ..

theorem length (p : Point) : p.opening.length = 12+p.part.length := by
  simp [opening,Point.first,after,time_size];omega

theorem bits (p : Point) :
    p.base.flag 1 = true ∧ p.base.flag 2 = true ∧
    p.base.flag 3 = true ∧ p.base.flag 4 = p.comment := by
  simp only [Base.flag,base,flags]
  cases p.comment <;> decide

theorem parse (p : Point) (tail : Bytes) :
    readBase (p.opening ++ tail) = some (p.base,little 2 p.extent ++ (p.part ++ tail)) :=
  base_iff.mpr ⟨p.legal,by rw [p.image,List.append_assoc,List.append_assoc]⟩

end Point
end RCompress.Gzip.Resume

namespace RCompress.Gzip.Resume.Point
open Wire

/-- A witness whose complete XLEN payload is precisely one
    structurally valid subfield, even for n = 0, 1, 2 or 3. -/
def fill (p : Point) :=
  if p.n.val+4 < 65536 then List.replicate p.n.val (1 : UInt8)
  else [65,112] ++ little 2 (p.n.val-4) ++ List.replicate (p.n.val-4) (1 : UInt8)

theorem fill_length (p : Point) : p.fill.length = p.n.val := by
  unfold fill
  split <;> simp <;> omega

theorem subfield (p : Point) :
    ∃ s : Subfield, s.Valid ∧ p.part ++ p.fill = s.bytes := by
  unfold part fill
  split
  next small =>
    refine ⟨⟨65,112,List.replicate p.n.val 1⟩,⟨(by decide : (112 : UInt8) ≠ 0),by simp⟩,?_⟩
    simp [Subfield.bytes]
  next big =>
    refine ⟨⟨65,112,List.replicate (p.n.val-4) 1⟩,⟨(by decide : (112 : UInt8) ≠ 0),by simp;omega⟩,?_⟩
    simp [Subfield.bytes]

theorem last_nonzero (p : Point) (pos : 0 < p.n.val) :
    p.fill[p.n.val-1]? = some 1 := by
  rw [fill]
  split
  · exact List.getElem?_replicate_of_lt (by omega)
  next large =>
    rw [List.getElem?_append_right (by simp;omega)]
    exact List.getElem?_replicate_of_lt (by simp;omega)

end RCompress.Gzip.Resume.Point
