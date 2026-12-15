import RCompress.Formats.Deflate.DGapsModel

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

def number (bs : List Batch) := (Zero.tall (Zero.lengths bs)).length

def weights (p : Nat) := Zero.weights p ++ prices 15

def vector (bs : List Batch) := Zero.coords (Zero.lengths bs) ++ coords bs values

def limit (p : Nat) := 318 - 18*p

def Valid (p : Nat) (xs : List Nat) := p ≤ 17 ∧ Weighted.Fits (weights p) (limit p) xs

theorem valid {xs : List Nat} (size : xs.length ≤ 318) :
    Valid (number (batches xs)) (vector (batches xs)) := by
  let bs := batches xs
  have le : (Zero.lengths bs).sum + charge bs values ≤ 318 := by
    have h := capacity xs size
    rw [stats,(Bank.built _).2.1] at h
    exact h
  have rest := appropriate bs values
  obtain ⟨pos,zero⟩ := Zero.valid (Zero.lengths bs)
  refine ⟨by change (Zero.tall (Zero.lengths bs)).length ≤ 17;omega,?_⟩
  apply Weighted.extend (Weighted.append zero rest)
  change _ ≤ 318-18*(Zero.tall (Zero.lengths bs)).length
  omega

theorem arity (p : Nat) : (weights p).length = p+122 := by
  have len : (prices 15).length = 105 := by decide +kernel
  rw [weights,List.length_append,len,Zero.weights,List.length_append]
  simp [Zero.prices]

theorem size_zero (bs : List Batch) : (Zero.coords (Zero.lengths bs)).length = number bs+17 := by
  have size := Weighted.arity (Zero.valid (Zero.lengths bs)).2
  rw [size]
  simp [Zero.weights,Zero.prices,number]

theorem partition {a b : List Batch} :
    number a = number b ∧ vector a = vector b ↔
      (Joint.group a 0).Perm (Joint.group b 0) ∧ coords a values = coords b values := by
  rw [← Zero.exact]
  constructor
  · rintro ⟨eq,same⟩
    obtain ⟨u,v⟩ := Weighted.separate same (by rw [size_zero,size_zero,eq])
    exact ⟨⟨eq,u⟩,v⟩
  · rintro ⟨⟨eq,u⟩,v⟩
    exact ⟨eq,by rw [vector,vector,u,v]⟩

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

def width (p : Nat) := Weighted.count (weights p) (limit p)

def start : Nat → Nat
  | 0 => 0
  | p+1 => start p + width p

def code (p : Nat) (xs : List Nat) := start p + Weighted.rank (weights p) (limit p) xs

def unpack (i : Nat) : Nat → Nat × List Nat
  | 0 => (0,Weighted.unrank (weights 0) (limit 0) i)
  | p+1 =>
    if i < start (p+1) then unpack i p
    else (p+1,Weighted.unrank (weights (p+1)) (limit (p+1)) (i-start (p+1)))

theorem ordered {p q : Nat} (le : p ≤ q) : start p ≤ start q := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem block {p : Nat} {xs : List Nat} (ok : Valid p xs) :
    start p ≤ code p xs ∧ code p xs < start (p+1) :=
  ⟨Nat.le_add_right ..,Nat.add_lt_add_left (Weighted.bound ok.2) _⟩

theorem inverse {p m : Nat} {xs : List Nat} (ok : Valid p xs) (le : p ≤ m) :
    unpack (code p xs) m = (p,xs) := by
  induction m with
  | zero =>
    have small : p = 0 := by omega
    subst p
    rw [unpack,code,start,Nat.zero_add,Weighted.decode ok.2]
  | succ n ih =>
    by_cases e : p = n+1
    · subst p
      rw [unpack,ite_eq_right (Nat.not_lt_of_le (block ok).1),code,Nat.add_sub_cancel_left,
        Weighted.decode ok.2]
    · have lt := Nat.lt_of_lt_of_le (block ok).2 (ordered (show p+1 ≤ n+1 by omega))
      rw [unpack,ite_eq_left lt,ih (by omega)]

theorem bound {p : Nat} {xs : List Nat} (ok : Valid p xs) : code p xs < start 18 :=
  Nat.lt_of_lt_of_le (block ok).2 (ordered (Nat.succ_le_succ ok.1))

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

def fingerprint (bs : List Batch) := code (number bs) (vector bs)

theorem read {xs : List Nat} (size : xs.length ≤ 318) :
    unpack (fingerprint (batches xs)) 17 = (number (batches xs),vector (batches xs)) :=
  inverse (valid size) (valid size).1

theorem agrees {xs ys : List Nat} (x : xs.length ≤ 318) (y : ys.length ≤ 318) :
    fingerprint (batches xs) = fingerprint (batches ys) ↔
    (Joint.group (batches xs) 0).Perm (Joint.group (batches ys) 0) ∧
      coords (batches xs) values = coords (batches ys) values := by
  rw [← partition]
  constructor
  · intro eq
    exact Prod.mk.inj ((read x).symm.trans (eq ▸ read y))
  · rintro ⟨p,v⟩;rw [fingerprint,fingerprint,p,v]

open Joint

theorem laws {xs ys : List Nat} (x : xs.length ≤ 318) (y : ys.length ≤ 318) :
    fingerprint (batches xs) = fingerprint (batches ys) ↔
    (group (batches xs) 0).Perm (group (batches ys) 0) ∧
    ∀ w, 0 < w → w < 16 → ∀ p, total p (group (batches xs) w) =
        total p (group (batches ys) w) := by
  rw [agrees x y,equal]

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

def grid := Weighted.prepare (weights 17) 318

theorem widen (p : Nat) : weights (p+1) = (p+1)::weights p := by
  simp only [weights,Zero.weights,Zero.at_next,List.cons_append]

theorem drop (p n : Nat) :
    (Weighted.prepare (weights (p+n)) 318).drop n =
      Weighted.prepare (weights p) 318 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show p+n.succ = p+n+1 by omega,widen,Weighted.prepare,Weighted.grid,List.map_cons,List.drop_succ_cons]
    exact ih

theorem trimmed {p : Nat} (le : p ≤ 17) :
    grid.drop (17-p) = Weighted.prepare (weights p) 318 := by
  have eq := drop p (17-p)
  rwa [Nat.add_sub_of_le le] at eq

def bases := ((List.range 18).map start).toArray

def base (p : Nat) := bases[p]?.getD 0

def fast (p : Nat) (xs : List Nat) :=
  base p + Weighted.lookup (grid.drop (17-p)) (weights p) (18*p) xs

def key (bs : List Batch) := fast (number bs) (vector bs)

theorem offset {p : Nat} (ok : p ≤ 17) : base p = start p := by
  rw [base,bases,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (by omega)]
  rfl

theorem agrees_fast {p : Nat} {xs : List Nat} (ok : Valid p xs) : fast p xs = code p xs := by
  have le : limit p ≤ 318 := Nat.sub_le ..
  have h := Weighted.correct le ok.2
  have small := ok.1
  rw [show 318-limit p = 18*p by unfold limit;omega] at h
  rw [fast,trimmed small,offset small,h,code]

theorem key_eq {xs : List Nat} (le : xs.length ≤ 318) :
    key (batches xs) = fingerprint (batches xs) := agrees_fast (valid le)

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

set_option maxRecDepth 8192 in
theorem size : start 18 = 2310160836331218459945776576075813504386362666369251228 := by
  decide +kernel

theorem bits {xs : List Nat} (le : xs.length ≤ 318) :
    key (batches xs) < 2^181 := by
  rw [key_eq le]
  exact Nat.lt_trans (bound (valid le)) (by rw [size];decide)

theorem cells : ((Weighted.grid (weights 17) 318).map List.length).sum = 44660 := by
  rw [Weighted.storage,arity]

theorem meaning {xs ys : List Nat} (x : xs.length ≤ 318) (y : ys.length ≤ 318) :
    key (batches xs) = key (batches ys) ↔
    (Joint.group (batches xs) 0).Perm (Joint.group (batches ys) 0) ∧
    ∀ w, 0 < w → w < 16 → ∀ p, Joint.total p (Joint.group (batches xs) w) =
      Joint.total p (Joint.group (batches ys) w) := by
  rw [key_eq x,key_eq y,laws x y]

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket
