import RCompress.Formats.Container.VarintMinimum

namespace RCompress.Wire.Varint.Stream
namespace Word

def save (a : Bytes) : BitVec 57 := BitVec.ofNat 57 (witness a)

theorem fits {a : Bytes} (ok : Pending a) : witness a < 2^57 := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 128) (show a.length ≤ 8 by have := ok.2;omega)
  have := (witness_band a).2
  omega

theorem saved {a : Bytes} (ok : Pending a) : (save a).toNat = witness a := by
  rw [save,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits ok)]

theorem top (a : Bytes) : (witness a).log2 = 7*a.length := by
  have ⟨left,right⟩ := witness_band a
  have pos : 0 < 128^a.length := Nat.pow_pos (by decide)
  apply (Nat.log2_eq_iff (by omega : witness a ≠ 0)).mpr
  rw [Nat.pow_succ',Nat.pow_mul]
  exact ⟨left,right⟩

theorem can_grow (a : Bytes) : witness a < 2^56 ↔ a.length+1 < 9 := by
  have ⟨left,right⟩ := witness_band a
  by_cases h : a.length ≤ 7
  · have := Nat.pow_le_pow_right (by decide : 0 < 128) h
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 128) (by omega : 8 ≤ a.length)
    omega

/-- Read only on a successful terminal when an exact byte echo is needed. -/
def spelling (q : Nat) : Bytes :=
  if q < 128 then [] else UInt8.ofNat (128+q%128)::spelling (q/128)
termination_by q
decreasing_by omega

theorem spell {a : Bytes} (h : High a) : spelling (witness a) = a := by
  induction a with
  | nil => rw [spelling];rfl
  | cons b bs ih =>
    obtain ⟨hb,rest⟩ := List.forall_mem_cons.mp h
    have := b.toNat_lt
    have := (witness_band bs).1
    have : 0 < 128^bs.length := Nat.pow_pos (by decide)
    change spelling (b.toNat-128+128*witness bs) = _
    rw [spelling,ite_eq_right (by omega),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by omega),Nat.zero_add,
      show 128+(b.toNat-128) = b.toNat by omega,UInt8.ofNat_toNat,ih rest]

end Word
end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream.Word

abbrev Reg := BitVec 57

/-- Clear the old sentinel and shift the whole next byte into its place.
    For another high byte, the continuation bit becomes the new sentinel. -/
def insert (q : Reg) (b : UInt8) : BitVec 64 :=
  let h := q.toNat.log2
  let d := BitVec.ofNat 64 q.toNat - (1#64 <<< h)
  d + (BitVec.ofNat 64 b.toNat <<< h)

def step (q : Reg) (b : UInt8) : Gate Reg Result :=
  if b.toNat < 128 then .accept ((insert q b).toNat,spelling q.toNat ++ [b])
  else if q.toNat < 2^56 then .need (BitVec.ofNat 57 (insert q b).toNat)
  else .reject

def scanner : Scanner Reg Result := ⟨.need 1,step⟩

end RCompress.Wire.Varint.Stream.Word

namespace RCompress.Wire.Varint.Stream.Word

variable {a : Bytes} {b : UInt8}

theorem insert_value (ok : Pending a) (b : UInt8) :
    (insert (save a) b).toNat = value a b.toNat := by
  let p := 128^a.length
  have plen : p ≤ 128^8 :=
    Nat.pow_le_pow_right (by decide) (by have := ok.2;omega)
  have wb := fits ok
  have lower := (witness_band a).1
  have old : (BitVec.ofNat 64 (witness a)).toNat = witness a := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have marker : (1#64 <<< (7*a.length)).toNat = p := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_one (by decide),Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
    exact Nat.mod_eq_of_lt (show p < 2^64 by omega)
  have inrange : (1#64 <<< (7*a.length)) ≤ BitVec.ofNat 64 (witness a) := by
    rw [BitVec.le_def,marker,old]
    exact lower
  have small := b.toNat_lt
  have product := Nat.mul_le_mul_left p (Nat.le_of_lt_succ (show b.toNat < 255+1 from small))
  have high : (BitVec.ofNat 64 b.toNat <<< (7*a.length)).toNat = p*b.toNat := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : b.toNat < 2^64),
      Nat.shiftLeft_eq,Nat.pow_mul,Nat.mul_comm]
    exact Nat.mod_eq_of_lt (show p*b.toNat < 2^64 by omega)
  have low : witness a = value a 0+p := by rw [witness,shift,Nat.mul_one]
  have lt : value a 0 < p := bound a
  unfold insert
  dsimp only
  rw [saved ok,top,BitVec.toNat_add,BitVec.toNat_sub_of_le inrange,marker,old,high,
    low,Nat.add_sub_cancel,shift a b.toNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem advance (hi : 128 ≤ b.toNat) (a : Bytes) :
    value a b.toNat = witness (a++[b]) := by
  rw [witness,append,value,value,show b.toNat-128+128*1 = b.toNat by omega]

theorem step_eq (ok : Pending a) (b : UInt8) :
    step (save a) b =
      if b.toNat < 128 then .accept (value a b.toNat,a++[b])
      else if a.length+1 < 9 then .need (save (a++[b])) else .reject := by
  unfold step
  rw [insert_value ok,saved ok,spell ok.1]
  split
  · rfl
  next high =>
    simp only [advance (by omega : 128 ≤ b.toNat),can_grow,save]

end RCompress.Wire.Varint.Stream.Word

namespace RCompress.Wire.Varint.Stream.Word

def project : Gate Bytes Result → Gate Reg Result
  | .need a => .need (save a)
  | .accept x => .accept x
  | .reject => .reject

variable {a xs tail raw : Bytes} {n : Nat}

theorem trace (ok : Pending a) (xs : Bytes) :
    scanner.feed (.need (save a)) xs =
      (Stream.scanner.feed (.need a) xs).map project id := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    rw [Scanner.need_cons,Scanner.need_cons]
    change scanner.feed (step (save a) b) xs = (Stream.scanner.feed (Stream.step a b) xs).map _ _
    rw [step_eq ok,Stream.step]
    split
    · rw [Scanner.accepted,Scanner.accepted];rfl
    next high =>
      split
      · exact ih ⟨more ok.1 (by omega),by simpa⟩
      · rw [Scanner.rejected,Scanner.rejected];rfl

theorem work (ok : Pending a) (xs : Bytes) :
    scanner.calls (.need (save a)) xs = Stream.scanner.calls (.need a) xs := by
  have eq := scanner.cost (.need (save a)) xs
  rw [trace ok] at eq
  rw [← Nat.add_right_cancel_iff (n := (Stream.scanner.feed (.need a) xs).2.length)]
  exact eq.trans (Stream.scanner.cost (.need a) xs).symm

theorem read_eq (xs : Bytes) : scanner.read xs = Stream.scanner.read xs := by
  change Scanner.finish (scanner.feed (.need (save [])) xs) =
    Scanner.finish (Stream.scanner.feed (.need []) xs)
  rw [trace start_ok]
  cases Stream.scanner.feed (.need []) xs with
  | mk gate tail => cases gate <;> rfl

theorem read_iff : scanner.read xs = some ((n,raw),tail) ↔
    field.accepts n raw ∧ xs = raw++tail := by
  rw [read_eq,Stream.read_iff]

theorem nine (xs : Bytes) : scanner.calls scanner.start xs ≤ min xs.length 9 := by
  change scanner.calls (.need (save [])) xs ≤ _
  rw [work start_ok]
  exact Stream.nine xs

end RCompress.Wire.Varint.Stream.Word

namespace RCompress.Wire.Varint.Stream.Word

/-- A sentinel may occupy only a multiple of seven bit positions. -/
def admissible (q : Reg) : Bool :=
  q.toNat != 0 && q.toNat.log2 % 7 == 0

theorem count_mono {i j : Nat} (h : i ≤ j) : count i ≤ count j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [block_size]
    exact Nat.le_trans ih (Nat.le_add_right ..)

theorem lengths {k : Nat} {a : Bytes} (l : count k ≤ rank a) (r : rank a < count (k+1)) :
    a.length = k := by
  by_cases low : a.length < k
  · have := room low;omega
  by_cases high : k < a.length
  · have le : count (k+1) ≤ count a.length := count_mono high
    have := (interval a).1
    omega
  omega

theorem admissible_iff (q : Reg) :
    admissible q ↔ ∃ a, Pending a ∧ save a = q := by
  simp only [admissible,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨nz,mod⟩
    let k := q.toNat.log2/7
    have log : q.toNat.log2 = 7*k := by unfold k;omega
    have lt := (Nat.log2_lt nz).mpr q.isLt
    have small : k < 9 := by omega
    have band := (Nat.log2_eq_iff nz).mp log
    rw [Nat.pow_succ',Nat.pow_mul,show 2^7 = 128 by decide] at band
    let i := count k + (q.toNat-128^k)
    have l : count k ≤ i := Nat.le_add_right ..
    have r : i < count (k+1) := by rw [block_size];unfold i;omega
    obtain ⟨hi,short,eq⟩ := inverse (Nat.lt_of_lt_of_le r (count_mono small))
    have len := lengths (a := restore i) (k := k) (by rw [eq];exact l) (by rw [eq];exact r)
    refine ⟨_,⟨hi,short⟩,BitVec.eq_of_toNat_eq ?_⟩
    rw [saved ⟨hi,short⟩,witness,shift,len,Nat.mul_one]
    rw [affine,len] at eq
    have : i = count k + (q.toNat-128^k) := rfl
    omega
  · rintro ⟨a,ok,rfl⟩
    rw [saved ok,top]
    have := (witness_band a).1
    have : 0 < 128^a.length := Nat.pow_pos (by decide)
    omega

theorem unpack {q : Reg} (ok : admissible q) :
    Pending (spelling q.toNat) ∧ save (spelling q.toNat) = q := by
  obtain ⟨a,good,rfl⟩ := (admissible_iff q).mp ok
  rw [saved good,spell good.1]
  exact ⟨good,rfl⟩

end RCompress.Wire.Varint.Stream.Word

namespace RCompress.Wire.Varint.Stream.EdgeTest

def transitions (a : Bytes) : Bool :=
  let q := Word.save a
  Word.admissible q && Word.spelling q.toNat == a &&
  (List.range 256).all fun n =>
    let b := UInt8.ofNat n
    let x := Word.step q b
    let y := step a b
    x == Word.project y &&
      (match x with
      | .need s => Word.admissible s && Word.spelling s.toNat == a++[b]
      | .accept (v,z) => observe a [b] == some v && z == a++[b]
      | .reject => a.length == 8 && n ≥ 128)

def boundaries (i : Nat) : Bool :=
  let q := BitVec.ofNat 57 i
  if Word.admissible q then
    let a := Word.spelling q.toNat
    a.length < 9 && a.all (fun b => 128 ≤ b.toNat) && Word.save a == q
  else
    let b := Word.spelling q.toNat
    Word.save b != q

end RCompress.Wire.Varint.Stream.EdgeTest
