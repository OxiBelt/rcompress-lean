import RCompress.Core.Reservoir
import RCompress.Formats.Zstd.SkipCount
import RCompress.Core.Residuals

namespace RCompress.Zstd.Skip
open Wire

def prior : State → Bytes
  | .inl h => h.rev.reverse
  | .inr n => little 4 (n.val+1)

def pulse (x : UInt8) (n : Nat) : Bytes := x :: List.replicate (n-1) 0

def need (x : UInt8) : State → Nat
  | .inl h =>
    let p := h.rev.reverse
    (4-p.length) + (value (unpack p) + 2^(8*p.length)*x.toNat)
  | .inr n => n.val+1

theorem positive (x : UInt8) (s : State) : 0 < need x s := by
  cases s with
  | inr => exact Nat.zero_lt_succ _
  | inl h => simp only [need,List.length_reverse];have := h.short;omega

theorem cutPulse (x : UInt8) {m n : Nat} (first : 0 < m) (room : m ≤ n) :
    pulse x n = pulse x m ++ List.replicate (n-m) 0 := by
  simp only [pulse,List.cons_append,List.replicate_append_replicate]
  rw [show m-1+(n-m) = n-1 by omega]

theorem pulse_value (x : UInt8) (m : Nat) : value (unpack (pulse x m)) = x.toNat := by
  have zero (n : Nat) : value (unpack (List.replicate n 0)) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,unpack_cons,value_append,ih,octet_value];simp
  rw [pulse,unpack_cons,value_append,octet_value,zero];simp

theorem consumed (x : UInt8) (s : State) (n : Nat) (room : need x s ≤ n) :
    ∃ rest, read (prior s ++ pulse x n) = some ((),rest) ∧ need x s + rest.length = n := by
  cases s with
  | inr k =>
    have small : k.val+1 < 2^(8*4) := by have h := k.isLt;unfold maximum at h;omega
    rw [read,prior,readLittle_emit small]
    have enough : k.val+1 ≤ n := room
    have len : (pulse x n).length = n := by simp [pulse];omega
    exact ⟨_,by simp only [Option.bind_eq_bind,Option.bind_some,drop,len,enough,↓reduceIte];rfl,
      by rw [List.length_drop,len,need];omega⟩
  | inl h =>
    let p := h.rev.reverse
    let m := 4-p.length
    let k := value (unpack p)+2^(8*p.length)*x.toNat
    have fit : m+k ≤ n := room
    have pos : 0 < m := by simp [m,p];have := h.short;omega
    have len : (p ++ pulse x m).length = 4 := by
      have relation : m=4-p.length := rfl
      rw [List.length_append,pulse,List.length_cons,List.length_replicate];omega
    have tag : LEField 4 k (p ++ pulse x m) := by
      refine ⟨len,?_⟩
      rw [unpack_append,value_append,pulse_value,unpack_length]
    obtain ⟨small,eq⟩ := leField_iff.mp tag
    change ∃ rest, read (p ++ pulse x n) = some ((),rest) ∧ m+k+rest.length = n
    rw [cutPulse x pos (by omega : m ≤ n),← List.append_assoc,eq,read,readLittle_emit small]
    refine ⟨(List.replicate (n-m) (0:UInt8)).drop k,?_,by rw [List.length_drop,List.length_replicate];omega⟩
    simp only [Option.bind_eq_bind,Option.bind_some,drop,List.length_replicate]
    rw [ite_eq_left (by omega)]

def slope : State → Nat
  | .inl h => 2^(8*h.rev.length)
  | .inr _ => 0

theorem slopes (s : State) : need 1 s = need 0 s + slope s := by
  cases s <;> simp [need,slope,Nat.add_assoc]

theorem separate (a b : State) (same : ∀ t, read (prior a ++ t) = read (prior b ++ t)) :
    a = b := by
  have agree (x : UInt8) : need x a = need x b := by
    let n := max (need x a) (need x b)
    obtain ⟨s,first,sa⟩ := consumed x a n (Nat.le_max_left ..)
    obtain ⟨t,second,tb⟩ := consumed x b n (Nat.le_max_right ..)
    rw [same,second] at first
    cases first;omega
  have base := agree 0
  have inc := agree 1
  rw [slopes,slopes] at inc
  have delta : slope a = slope b := by omega
  cases a with
  | inr i =>
    cases b with
    | inr j => simp [need] at base;exact congrArg Sum.inr (Fin.ext base)
    | inl s =>
      have ne := Nat.two_pow_pos (8*s.rev.length)
      simp only [slope] at delta;omega
  | inl u =>
    cases b with
    | inr i =>
      have ne := Nat.two_pow_pos (8*u.rev.length)
      simp only [slope] at delta;omega
    | inl v =>
      simp only [slope] at delta
      have lengths : u.rev.length = v.rev.length := by
        rcases Nat.lt_trichotomy u.rev.length v.rev.length with lt|eq|gt
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2)
            (by omega : 8*u.rev.length < 8*v.rev.length)
          omega
        · exact eq
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2)
            (by omega : 8*v.rev.length < 8*u.rev.length)
          omega
      simp only [need,List.length_reverse,lengths] at base
      have valueEq : value (unpack u.rev.reverse) = value (unpack v.rev.reverse) := by omega
      have left : LEField v.rev.length (value (unpack v.rev.reverse)) u.rev.reverse :=
        ⟨by simp [lengths],valueEq⟩
      have right : LEField v.rev.length (value (unpack v.rev.reverse)) v.rev.reverse :=
        ⟨List.length_reverse,rfl⟩
      have eq := (leField_iff.mp left).2.trans (leField_iff.mp right).2.symm
      have letters := List.reverse_inj.mp eq
      cases u;cases v;congr

theorem witnesses : Witnesses read prior := by
  refine ⟨?_,?_,separate⟩
  · intro i
    cases i with
    | inl h =>
      have short := h.short
      have miss : readLittle 4 h.rev.reverse = none := by
        simp [readLittle,cut,List.length_take,Nat.min_eq_right (by omega : h.rev.length ≤ 4),
          show h.rev.length ≠ 4 by omega]
      rw [read,prior,miss];rfl
    | inr k =>
      have small : k.val+1 < 2^(8*4) := by have h := k.isLt;unfold maximum at h;omega
      rw [read,prior,← List.append_nil (little _ _),readLittle_emit small]
      rfl
  · intro i
    obtain ⟨rest,ok,len⟩ := consumed 0 i (need 0 i) (Nat.le_refl _)
    have nil : rest = [] := List.length_eq_zero_iff.mp (by omega)
    subst rest;exact ⟨_,_,ok⟩

def numbering : Numbering State :=
  (Scanner.numbered 3).choice (Numbering.numbers maximum (by decide))

theorem count : numbering.count = 4311810304 := by decide +kernel

theorem minimum {σ : Type} (p : Scanner σ Unit) (same : p.read = read)
    (n : Nat) (code : σ → Nat) (inj : ∀ x y, code x = code y → x = y)
    (fits : ∀ x, code x < n) : 4311810304 ≤ n := by
  rw [← count]
  exact witnesses.minimum numbering p same n code inj fits

def save (s : State) := BitVec.ofNat 33 (numbering.rank s)

def load (v : BitVec 33) : Option State :=
  if v.toNat < numbering.count then some (numbering.unrank v.toNat) else none

theorem recover (s : State) : load (save s) = some s := by
  have fit : numbering.rank s < 2^33 :=
    Nat.lt_of_lt_of_le (numbering.bound s) (by rw [count];decide)
  rw [load,save,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,ite_eq_left (numbering.bound s),
    numbering.decode]

theorem noWord {σ : Type} (p : Scanner σ Unit) (same : p.read = read) (encode : σ → UInt32)
    (inj : ∀ x y, encode x = encode y → x = y) : False := by
  have bound := minimum p same (2^32) (fun x => (encode x).toNat)
    (fun x y eq => inj x y (UInt32.toNat_inj.mp eq)) (fun x => (encode x).toNat_lt)
  omega

end RCompress.Zstd.Skip
