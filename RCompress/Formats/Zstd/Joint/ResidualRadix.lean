import RCompress.Formats.Zstd.Joint.ResidualMaximum

namespace RCompress.Zstd.Joined.Stored.Compact.Radix
open LZ

def slots (k : Kind) (h : Nat) := k.top h+1 + if k.exceptional h then 1 else 0

def digit (k : Kind) (h : Nat) (a : Option Nat) := a.getD (k.top h+1)

def read (k : Kind) (h j : Nat) : Option Nat :=
  if j ≤ k.top h then some j else none

theorem width (k : Kind) (h : Nat) : slots k h = (k.classes h).length := by
  rw [slots,Kind.classes]
  split <;> simp

theorem fits (k : Kind) (h x : Nat) : digit k h (k.code h x) < slots k h ∧
    read k h (digit k h (k.code h x)) = k.code h x := by
  cases hit : k.code h x with
  | none =>
    have := (Kind.special hit).2
    simp [digit,slots,read,this,Nat.not_succ_le_self]
  | some j =>
    have le := Kind.inRange hit
    simp [digit,slots,read,le];omega

def join (base low high : Nat) := low + base*high

theorem safe {base low high n : Nat} (a : low < base) (b : high < n) :
    join base low high < base*n := by
  have le := Nat.mul_le_mul_left base b
  rw [Nat.mul_succ] at le
  unfold join
  omega

theorem low {base x : Nat} (ok : x < base) (y : Nat) : join base x y % base = x := by
  rw [join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ok]

theorem high {base x : Nat} (ok : x < base) (y : Nat) : join base x y / base = y := by
  rw [join,Nat.add_mul_div_left _ _ (by omega : 0 < base),Nat.div_eq_of_lt ok,Nat.zero_add]

def value (u : Bool) (s : Position) :=
  let i := s.prior
  join (slots (litKind u) i) (digit (litKind u) i s.key.lit)
    (join (slots .sequences (i/3)) (digit .sequences (i/3) s.key.seq) (Joined.code s.late))

def pack (u : Bool) (s : Position) := BitVec.ofNat 47 (value u s)

def unpack (u : Bool) (i : Nat) (word : BitVec 47) : Position :=
  let a := slots (litKind u) i
  let b := slots .sequences (i/3)
  let d := word.toNat
  ⟨i,restore (d/a/b),⟨read (litKind u) i (d%a),read .sequences (i/3) ((d/a)%b)⟩⟩

theorem exact (u : Bool) (i : Nat) (ts : List Token) (limit : i+ts.length ≤ 131072) :
    let s := atRow u i ts
    value u s < 2^47 ∧ unpack u i (pack u s) = s := by
  obtain ⟨left,a⟩ := fits (litKind u) i (Group.pool ts).length
  obtain ⟨right,b⟩ := fits .sequences (i/3) (count ts)
  obtain ⟨inv,c⟩ := Joined.inverse (limited ts)
  have le : value u (atRow u i ts) < 2^47 := by
    have bound := safe left (safe right c)
    have top := Volume.bound u limit
    rw [← computed,size,← width,← width,Nat.mul_comm (15*(ts.length+1)+1),Nat.mul_assoc] at top
    exact Nat.lt_of_lt_of_le bound (Nat.le_trans top Volume.width.2)
  refine ⟨le,?_⟩
  simp only [unpack,pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt le]
  simp only [value,atRow,signature,classify,low left,high left,low right,high right,a,b,inv]

end RCompress.Zstd.Joined.Stored.Compact.Radix
