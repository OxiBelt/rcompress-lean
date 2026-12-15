import RCompress.Formats.Container.PackedGaps

namespace RCompress.Container.Gaps.Batch

variable {k : Nat}

def number : List (Fin k) → Nat
  | [] => 0
  | a::as => a.val+k*number as

theorem bounded (xs : List (Fin k)) : number xs < k^xs.length := by
  induction xs with
  | nil => simp [number]
  | cons a as ih =>
    have le := Nat.mul_le_mul_left k ih
    rw [Nat.mul_succ] at le
    rw [number,List.length_cons,Nat.pow_succ']
    have := a.isLt
    omega

theorem flatten (xs ys : List (Fin k)) :
    number (xs++ys) = number xs + k^xs.length * number ys := by
  induction xs with
  | nil => simp [number]
  | cons a xs ih =>
    rw [List.cons_append,List.length_cons,number,number,ih,Nat.pow_succ',
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem agreement (pos : 0 < k) (xs : List (Fin k)) :
    (Choices.numbering k pos xs.length).rank ⟨xs,rfl⟩ = number xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.val+k*(Choices.numbering k pos xs.length).rank ⟨xs,rfl⟩ = _
    rw [ih];rfl

theorem exact (pos : 0 < k) {n : Nat} (xs : Choices k n) :
    (Choices.numbering k pos n).rank xs = number xs.val := by
  obtain ⟨v,rfl⟩ := xs
  exact agreement pos v

theorem digits (pos : 0 < k) (xs : List (Fin k)) :
    ((Choices.numbering k pos xs.length).unrank (number xs)).val = xs := by
  rw [← agreement pos,Numbering.decode]

end RCompress.Container.Gaps.Batch

namespace RCompress.Container.Gaps.Batch

structure Block (k : Nat) where
  length : Nat
  value : Nat
  valid : value < k^length
  deriving Repr, BEq, DecidableEq

variable {k : Nat}

def code (xs : List (Fin k)) : Block k := ⟨xs.length, number xs, bounded xs⟩

def join (a b : Block k) : Block k :=
  ⟨a.length+b.length, a.value+k^a.length*b.value,by
    have lim := Nat.mul_le_mul_left (k^a.length) b.valid
    rw [Nat.mul_succ] at lim
    rw [Nat.pow_add]
    have := a.valid
    omega⟩

theorem linked (xs ys : List (Fin k)) : join (code xs) (code ys) = code (xs++ys) := by
  simp [join,code,flatten]

theorem reversible (pos : 0 < k) (b : Block k) :
    ∃ xs, code xs = b := by
  obtain ⟨n,x,fit⟩ := b
  let ids := Choices.numbering k pos n
  have valid : x < ids.count := by rw [Choices.count pos];exact fit
  let v := ids.unrank x
  have val : number v.val = x := (exact pos v).symm.trans (ids.encode x valid)
  have len := v.property
  simp only [code]
  exact ⟨v.val,by simp [len,val]⟩

theorem assoc (pos : 0 < k) (a b c : Block k) :
    join (join a b) c = join a (join b c) := by
  obtain ⟨x,rfl⟩ := reversible pos a
  obtain ⟨y,rfl⟩ := reversible pos b
  obtain ⟨z,rfl⟩ := reversible pos c
  simp only [linked,List.append_assoc]

def combine (bs : List (Block k)) := bs.foldl join (code [])

theorem packed (xs : List (List (Fin k))) :
    combine (xs.map code) = code xs.flatten := by
  have loop (ys : List (Fin k)) : (xs.map code).foldl join (code ys) = code (ys++xs.flatten) := by
    induction xs generalizing ys with
    | nil => simp
    | cons a as ih => rw [List.map_cons,List.foldl_cons,linked,ih];simp
  exact loop []

end RCompress.Container.Gaps.Batch

namespace RCompress.Container.Gaps.Batch

def shifted {w : Nat} (x y : BitVec w) (h : Nat) :=
  if h < w then x + (y <<< h) else x

theorem shifted_eq (x y w h : Nat) :
    shifted (BitVec.ofNat w x) (BitVec.ofNat w y) h = BitVec.ofNat w (x+2^h*y) := by
  have product : BitVec.ofNat w y <<< h = BitVec.ofNat w (2^h*y) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      Nat.mod_mul_mod,Nat.mul_comm]
  rw [shifted,BitVec.ofNat_add,← product]
  split
  · rfl
  next big => rw [BitVec.shiftLeft_eq_zero (by omega),BitVec.add_zero]

theorem power_step (r w : Nat) (a b : Block (2^r))
    (fits : r*(a.length+b.length) ≤ w) :
    (shifted (BitVec.ofNat w a.value) (BitVec.ofNat w b.value)
      (r*a.length)).toNat = (join a b).value := by
  have small := (join a b).valid
  change (join a b).value < (2^r)^(a.length+b.length) at small
  rw [← Nat.pow_mul] at small
  have safe := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) fits)
  rw [shifted_eq,Nat.pow_mul,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt safe

end RCompress.Container.Gaps.Batch
