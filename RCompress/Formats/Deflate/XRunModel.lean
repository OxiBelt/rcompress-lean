import RCompress.Formats.Deflate.DonorFlanks
import RCompress.Formats.Deflate.ZeroHeader

namespace RCompress.Deflate.Describe.Transpose
open Joint

/-- Charge only positive widths. The separate availability condition
    excludes zero prices for active symbols. -/
def fee (p : Prices) (w n : Nat) : Nat :=
  if w = 0 ∨ n = 0 then 0 else p w + Pulse.tail (p w) (p 16) (n-1)

def work (p : Prices) (bs : List Batch) :=
  (bs.map fun b => fee p b.value b.size).sum

def energy (p : Prices) (xs : List Nat) := work p (batches xs)

def Live (p : Prices) (xs : List Nat) := ∀ w ∈ xs, 0 < w → 0 < p w

def Usable (p : Prices) (bs : List Batch) := ∀ b ∈ bs, 0 < b.value → 0 < p b.value

theorem charged {p : Prices} {b : Batch} (lo : 0 < b.value) (hi : b.value < 16) :
    rate p b = if p b.value = 0 then none else some (fee p b.value b.size) := by
  obtain ⟨w,n⟩ := b
  rw [Pulse.equivalent lo hi]
  simp [Pulse.price,fee,Batch.size,Nat.ne_of_gt lo]

theorem work_cons (p : Prices) (b : Batch) (bs : List Batch) :
    work p (b::bs) = fee p b.value b.size + work p bs := rfl

theorem work_append (p : Prices) (a b : List Batch) : work p (a++b) = work p a + work p b := by
  simp [work]

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Joint

variable {p : Prices} {bs : List Batch}

theorem live_iff (p : Prices) (xs : List Nat) : Live p xs ↔ Usable p (batches xs) := by
  have test (rows : List Batch) : Live p (rows.flatMap Batch.expand) ↔ Usable p rows := by
    constructor
    · intro all b mem pos
      exact all _ (List.mem_flatMap.mpr ⟨b,mem,by simp [Batch.expand,Batch.size]⟩) pos
    · intro all w mem pos
      obtain ⟨b,inBs,has⟩ := List.mem_flatMap.mp mem
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp has
      exact all _ inBs pos
  have eq := test (batches xs)
  rwa [decode_batches] at eq

theorem need {n : Nat} (bound : LengthsOK bs) (ok : total p bs = some n) :
    Usable p bs := by
  induction bs generalizing n with
  | nil => simp [Usable]
  | cons b bs ih =>
    obtain ⟨a,r⟩ := List.forall_mem_cons.mp bound
    rw [total_cons] at ok
    obtain ⟨_,_,one,tail,_⟩ := plus_some.mp ok
    refine List.forall_mem_cons.mpr ⟨fun pos => ?_,ih r tail⟩
    rw [charged pos a] at one
    split at one
    · contradiction
    · omega

theorem price (bound : LengthsOK bs) (ok : Usable p bs) :
    total p bs = plus (some (work p bs)) (total p (group bs 0)) := by
  induction bs with
  | nil => simp [work,group]
  | cons b bs ih =>
    obtain ⟨a,r⟩ := List.forall_mem_cons.mp bound
    obtain ⟨live,rest⟩ := List.forall_mem_cons.mp ok
    have tail := ih r rest
    rw [total_cons,tail,work_cons]
    simp only [group,List.filter_cons]
    by_cases zero : b.value = 0
    · rw [ite_eq_left (by simp [zero]),total_cons]
      simp only [fee,zero,true_or,↓reduceIte,Nat.zero_add]
      exact plus_left_comm ..
    · have pos := Nat.pos_of_ne_zero zero
      rw [ite_eq_right (by simp [zero]),charged pos a,ite_eq_right (Nat.ne_of_gt (live pos)),
        ← plus_assoc]
      rfl

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Joint

/-- A new width vector requires no new positive symbol and has the
    original sequence of zero runs. Its positive runs may differ. -/
structure Compatible (xs ys : List Nat) : Prop where
  support : ∀ w ∈ ys, 0 < w → w ∈ xs
  zeros : group (batches ys) 0 = group (batches xs) 0

theorem Compatible.refl (xs : List Nat) : Compatible xs xs :=
  ⟨fun _ h _ => h,rfl⟩

theorem Compatible.trans {xs ys zs : List Nat} (h : Compatible xs ys) (k : Compatible ys zs) :
    Compatible xs zs := ⟨fun w mem pos => h.support _ (k.support w mem pos) pos,
      k.zeros.trans h.zeros⟩

variable {xs ys : List Nat} {p : Prices}

theorem identical (x : LengthsOK (batches xs)) (y : LengthsOK (batches ys))
    (fits : Compatible xs ys) {n : Nat} (ok : total p (batches xs) = some n) :
    ∃ m, total p (batches ys) = some m ∧ m + energy p xs = n + energy p ys := by
  have old := need x ok
  have live : Live p ys := fun w h pos =>
    (live_iff ..).mpr old w (fits.support w h pos) pos
  rw [price x old] at ok
  obtain ⟨a,z,left,zero,eq⟩ := plus_some.mp ok
  cases left
  rw [price y ((live_iff ..).mp live),fits.zeros,zero]
  exact ⟨_,rfl,by unfold energy;omega⟩

theorem predicted (x : LengthsOK (batches xs)) (y : LengthsOK (batches ys))
    (fits : Compatible xs ys) {c : Joint.Choice} (ok : Candidate (batches xs) c) :
    ∃ cost, Candidate (batches ys) ⟨c.fields,cost⟩ ∧
      cost + energy (Raw c.fields) xs = c.price + energy (Raw c.fields) ys := by
  obtain ⟨v,hit,fee⟩ := ok.cost
  obtain ⟨m,got,pay⟩ := identical x y fits hit
  exact ⟨14+3*c.fields.length+m,⟨ok.shape,_,got,rfl⟩,by omega⟩

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic Joint

variable {a b : Books}

theorem base (count : CountsOK a) (legal : Legal .complete a.literals a.distances) :
    ∃ c, Zeros.pick (batches (input a)) = some c ∧ Candidate (batches (input a)) c ∧
      c.price = (Zeros.bits a).length := by
  obtain ⟨_,_,witness⟩ := write_exists count legal
  obtain ⟨x,ok,_⟩ := from_bits witness
  obtain ⟨c,hit,good,_⟩ := Joint.optimal (in_range a) x ok
  obtain ⟨z,got,fee⟩ := to_bits count legal good
  rw [Zeros.pick_eq (Zeros.fits count),Zeros.bits_eq count]
  refine ⟨_,hit,good,?_⟩
  simp only [bitsOf,Joint.emit,Joint.design,hit,Option.bind_eq_bind,Option.bind_some,got,
    Option.map_some,Option.getD_some,(prepared got).2.1,fee]

theorem no_higher (left : CountsOK a) (old : Legal .complete a.literals a.distances)
    (right : CountsOK b) (yes : Legal .complete b.literals b.distances)
    {c : Joint.Choice} (hit : Zeros.pick (batches (input a)) = some c)
    (fits : Compatible (input a) (input b)) :
    (Zeros.bits b).length + energy (Raw c.fields) (input a) ≤
      (Zeros.bits a).length + energy (Raw c.fields) (input b) := by
  obtain ⟨x,eq,can,price⟩ := base left old
  rw [hit] at eq
  cases eq
  obtain ⟨_,valid,charge⟩ := predicted (in_range a) (in_range b) fits can
  obtain ⟨z,write,bits⟩ := to_bits right yes valid
  have h := Zeros.optimal right yes (prepared write).1
  rw [(prepared write).2.1,bits] at h
  dsimp only at h
  omega

end RCompress.Deflate.Describe.Transpose
