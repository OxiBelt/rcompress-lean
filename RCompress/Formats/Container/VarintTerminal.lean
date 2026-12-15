import RCompress.Formats.Container.VarintRegister

namespace RCompress.Wire.Varint.Stream.Terminal

/-- Spelling at a specified extent. Unlike the shortest writer, this
    preserves redundant terminal zero groups. -/
def expand : Nat → Nat → Bytes
  | 0,_ => []
  | 1,n => [UInt8.ofNat n]
  | k+2,n => UInt8.ofNat (128+n%128)::expand (k+1) (n/128)

theorem extent (k n : Nat) : (expand k n).length = k := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k+2 => rw [expand,List.length_cons,ih (k+1) (by omega)]

variable {a : Bytes} {n k : Nat}

theorem raw (h : Spells n a) : expand a.length n = a := by
  induction h with
  | stop b _ => simp [expand]
  | @more v xs b big hit ih =>
    have pos := hit.bounds.1
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [Nat.succ_eq_add_one] at eq
    have := b.toNat_lt
    rw [List.length_cons,eq,expand,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by omega),Nat.zero_add,
      show 128+(b.toNat-128) = b.toNat by omega,UInt8.ofNat_toNat,← eq,ih]

theorem spelling (pos : 0 < k) (small : n < 128^k) : Spells n (expand k n) := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 =>
      have e : (UInt8.ofNat n).toNat = n := by
        rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
      have s := Spells.stop (UInt8.ofNat n) (by omega)
      rwa [e] at s
    | k+2 =>
      rw [Nat.pow_succ] at small
      have rest := ih (k+1) (by omega) (n := n/128) (by omega)
        ((Nat.div_lt_iff_lt_mul (by decide)).mpr small)
      let b := UInt8.ofNat (128+n%128)
      have e : b.toNat = 128+n%128 := by
        unfold b
        rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
      have s := Spells.more b (by omega) rest
      rwa [show b.toNat-128+128*(n/128) = n by omega] at s

theorem precise : field.accepts n a ↔
    0 < a.length ∧ a.length ≤ 9 ∧ n < 128^a.length ∧ expand a.length n = a := by
  constructor
  · intro ok
    exact ⟨ok.1.bounds.1,ok.2,ok.1.bounds.2,raw ok.1⟩
  · rintro ⟨pos,len,lt,eq⟩
    exact ⟨by simpa only [eq] using spelling pos lt,len⟩

abbrev Cell := BitVec 64

def encode (k n : Nat) : Cell := BitVec.ofNat 64 (128^k + n)

def width (q : Cell) := q.toNat.log2/7

def magnitude (q : Cell) : Cell := q - (1#64 <<< q.toNat.log2)

def read (q : Cell) : Result :=
  let v := (magnitude q).toNat
  (v,expand (width q) v)

end RCompress.Wire.Varint.Stream.Terminal

namespace RCompress.Wire.Varint.Stream.Terminal

variable {a : Bytes} {n k : Nat}

theorem number (n : Nat) (k : Nat) (cap : k ≤ 9) (lt : n < 128^k) :
    (encode k n).toNat = 128^k + n := by
  have := Nat.pow_le_pow_right (by decide : 0 < 128) cap
  rw [encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem leading (cap : k ≤ 9) (lt : n < 128^k) : (encode k n).toNat.log2 = 7*k := by
  rw [number _ _ cap lt]
  have pos : 0 < 128^k := Nat.pow_pos (by decide)
  rw [Nat.log2_eq_iff (by omega),Nat.pow_succ',Nat.pow_mul,show 2^7 = (128 : Nat) by decide]
  omega

theorem remove (cap : k ≤ 9) (lt : n < 128^k) : (magnitude (encode k n)).toNat = n := by
  have upper := Nat.pow_le_pow_right (by decide : 0 < 128) cap
  have marker : (1#64 <<< (7*k)).toNat = 128^k := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_one (by decide),Nat.shiftLeft_eq,Nat.one_mul,
      Nat.pow_mul]
    exact Nat.mod_eq_of_lt (show 128^k < 2^64 by omega)
  have le : (1#64 <<< (7*k)) ≤ encode k n := by
    rw [BitVec.le_def,marker,number _ _ cap lt];omega
  rw [magnitude,leading cap lt,BitVec.toNat_sub_of_le le,number _ _ cap lt,marker]
  omega

theorem recover (h : field.accepts n a) : read (encode a.length n) = (n,a) := by
  obtain ⟨_,cap,lt,same⟩ := precise.mp h
  rw [read,remove cap lt,width,leading cap lt]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 7),same]

/-- Encode the last group with its high bit set. It becomes the
    sentinel one position beyond the result, even for nine bytes. -/
def closeWord (q : Word.Reg) (b : UInt8) := Word.insert q (UInt8.ofNat (128+b.toNat))

theorem final {b : UInt8} (ok : Pending a) (low : b.toNat < 128) :
    closeWord (Word.save a) b = encode (a.length+1) (value a b.toNat) := by
  have h := (stopped (a := a) (b := []) ok.1 low (n := value a b.toNat)).mpr ⟨rfl,rfl⟩
  have lt : value a b.toNat < 128^(a.length+1) := by simpa using h.bounds.2
  have cap : a.length+1 ≤ 9 := ok.2
  apply BitVec.eq_of_toNat_eq
  rw [closeWord,Word.insert_value ok,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega),
    number _ _ cap lt,shift,shift a b.toNat,Nat.mul_add,Nat.pow_succ]
  omega

theorem sealed {b : UInt8} (ok : Pending a) (low : b.toNat < 128) :
    read (closeWord (Word.save a) b) = (value a b.toNat,a++[b]) := by
  have h : field.accepts (value a b.toNat) (a++[b]) :=
    ⟨(stopped ok.1 low).mpr ⟨rfl,rfl⟩,by simp;have := ok.2;omega⟩
  rw [final ok low,← show (a++[b]).length = a.length+1 by simp]
  exact recover h

end RCompress.Wire.Varint.Stream.Terminal

namespace RCompress.Wire.Varint.Stream.Terminal

/-- The independent domain of bytes consists of a pending high part
    and the terminating octet. Even small values can have nine lengths. -/
abbrev Complete := State × Fin 128

def completion : Numbering Complete :=
  numbers.pair (Numbering.numbers 128 (by decide))

def output (x : Complete) : Result :=
  (value x.1.val x.2.val,x.1.val++[UInt8.ofNat x.2.val])

theorem legal (x : Complete) : field.accepts (output x).1 (output x).2 := by
  rcases x with ⟨⟨a,hi,lt⟩,⟨b,small⟩⟩
  have octet : (UInt8.ofNat b).toNat = b := by
    rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,by simp [output];omega⟩
  change Spells (value a b) (a++[UInt8.ofNat b])
  exact (stopped hi (by omega : (UInt8.ofNat b).toNat < 128)).mpr ⟨rfl,by rw [octet]⟩

theorem represent {a : Bytes} {n : Nat} (ok : field.accepts n a) : ∃ x, output x = (n,a) := by
  obtain ⟨h,cap⟩ := ok
  obtain ⟨v,b,rfl,hi,lo⟩ : ∃ v b, a = v++[b] ∧ High v ∧ b.toNat < 128 := by
    clear cap
    induction h with
    | stop b low => exact ⟨[],b,rfl,by simp [High],low⟩
    | more b high prev ih =>
      obtain ⟨v,c,rfl,hi,lo⟩ := ih
      exact ⟨b::v,c,rfl,List.forall_mem_cons.mpr ⟨high,hi⟩,lo⟩
  have eq := ((stopped hi lo).mp h).2
  refine ⟨(⟨v,hi,by simp at cap;omega⟩,⟨b.toNat,lo⟩),?_⟩
  simp only [output,UInt8.ofNat_toNat,← eq]

theorem unique (x y : Complete) (h : (output x).2 = (output y).2) : x = y := by
  have len := congrArg List.length h
  simp only [output,List.length_append,List.length_singleton] at len h
  have ⟨same,last⟩ := List.append_inj h (by omega)
  apply Prod.ext (Subtype.ext same)
  apply Fin.ext
  have := congrArg UInt8.toNat (List.cons.inj last).1
  rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
  exact this

def Possible (α : Type) :=
  ∃ (save : Result → α) (restore : α → Bytes), ∀ n a, field.accepts n a → restore (save (n,a)) = a

theorem minimum {α : Type} (q : Numbering α) (ok : Possible α) :
    completion.count ≤ q.count := by
  obtain ⟨f,g,eq⟩ := ok
  refine completion.minimum (fun x => q.rank (f (output x))) ?_ _ (fun x => q.bound _)
  intro x y same
  have h := congrArg q.unrank same
  rw [q.decode,q.decode] at h
  apply unique
  rw [← eq _ _ (legal x),← eq _ _ (legal y)]
  exact congrArg g h

theorem bits (n : Nat) : Possible (BitVec n) ↔ 64 ≤ n := by
  constructor
  · intro h
    have fit : completion.count ≤ 2^n := minimum (Numbering.word n) h
    have big : 2^63 < completion.count := by decide +kernel
    by_cases small : n ≤ 63
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
      omega
    · omega
  · intro enough
    refine ⟨fun x => BitVec.ofNat n (encode x.2.length x.1).toNat,
      fun y => (read (BitVec.ofNat 64 y.toNat)).2,?_⟩
    intro v a ok
    have lt := Nat.lt_of_lt_of_le (encode a.length v).isLt
      (Nat.pow_le_pow_right (by decide : 0 < 2) enough)
    dsimp only
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,BitVec.ofNat_toNat]
    simpa using congrArg Prod.snd (recover ok)

end RCompress.Wire.Varint.Stream.Terminal
