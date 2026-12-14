import RCompress.Prefix.KeyCapacity
import RCompress.Prefix.ActiveDirectory

namespace RCompress.PrefixCode.Threshold.Mixed
open Wire Slice Enumerate

/-- One byte address space. Short codes use the smaller rank space.
    The escape carries the ordinary full rank, without renumbering.
    Reject a long word whose class could have used the short rank. -/
structure Plan where
  small : Oracle
  large : Oracle

def Ready (p : Plan) := Correct 135 p.small ∧ Correct 254 p.large

def build : Option Plan := do
  let a ← Packed.prepare 135 32
  let b ← Packed.prepare 254 36
  return ⟨Packed.access a 135,Packed.access b 254⟩

theorem built : ∃ p, build = some p ∧ Ready p := by
  obtain ⟨a,h,_⟩ := Packed.allocated (Packed.enough32 (by decide : 135 ≤ 136))
    (by decide) Packed.room.1
  obtain ⟨b,k,_⟩ := Packed.full_size
  refine ⟨⟨Packed.access a 135,Packed.access b 254⟩,by simp [build,h,k],?_,?_⟩
  · exact Packed.accurate (Packed.enough32 (by decide)) h
  · exact Packed.accurate covers_all k

def ordinal (p : Plan) (xs : List Nat) :=
  if xs.sum ≤ 135 then save p.small 0 135 xs else sparse + save p.large 0 254 xs

def lookup (p : Plan) (n : Nat) : Option (List Nat) :=
  if n < sparse then some (extract p.small 0 1 135 n 10)
  else if n < sparse+classes then
    let xs := extract p.large 0 1 254 (n-sparse) 10
    if xs.sum ≤ 135 then none else some xs
  else none

def put (p : Plan) (xs : List Nat) := Reserve.emit 4 sparse (ordinal p xs)
def read (p : Plan) (data : Bytes) : Option (List Nat × Bytes) := do
  let (i,tail) ← Reserve.read 4 sparse data
  let xs ← lookup p i
  return (xs,tail)

variable {p : Plan} {xs : List Nat} {n b : Nat} {f : Oracle}

theorem fits : sparse ≤ 2^(8*4) ∧ sparse + classes ≤ Reserve.room 4 sparse := by
  decide +kernel

theorem saved (valid : Correct b f) (ok : Legal 10 1 b xs) :
    save f 0 b xs < count 10 1 b ∧ extract f 0 1 b (save f 0 b xs) 10 = xs := by
  have live : Reach 0 (b-b) (2*1) := by rw [Nat.sub_self]; exact .root (by decide)
  obtain ⟨lt,eq⟩ := encode ok
  rw [save_eq valid ok (by decide) live (Nat.le_refl _)]
  exact ⟨lt,(extract_eq valid lt (by decide) live (Nat.le_refl _)).trans eq⟩

theorem pulled (valid : Correct b f) (lt : n < count 10 1 b) :
    Legal 10 1 b (extract f 0 1 b n 10) ∧ save f 0 b (extract f 0 1 b n 10) = n := by
  have live : Reach 0 (b-b) (2*1) := by rw [Nat.sub_self]; exact .root (by decide)
  obtain ⟨ok,eq⟩ := decode lt
  rw [extract_eq valid lt (by decide) live (Nat.le_refl _)]
  exact ⟨ok,(save_eq valid ok (by decide) live (Nat.le_refl _)).trans eq⟩

theorem rank_exact (ready : Ready p) (ok : Legal 10 1 254 xs) :
    ordinal p xs < Reserve.room 4 sparse ∧ lookup p (ordinal p xs) = some xs ∧
      (put p xs).length = (if xs.sum ≤ 135 then 4 else 5) := by
  have room := fits.2
  rw [put,Reserve.lengths,ordinal]
  split
  next small =>
    obtain ⟨lt,eq⟩ := saved ready.1 (xs := xs) ⟨ok.1,ok.2.1,small⟩
    rw [neighbors.1] at lt
    change save _ _ _ _ < sparse at lt
    simp only [lookup,lt,↓reduceIte,eq]
    exact ⟨by omega,by trivial,by trivial⟩
  next large =>
    obtain ⟨lt,eq⟩ := saved ready.2 ok
    rw [Series.cardinal] at lt
    change save _ _ _ _ < classes at lt
    simp [lookup,lt,eq,large]
    omega

theorem valid (ready : Ready p) (got : lookup p n = some xs) :
    Legal 10 1 254 xs ∧ ordinal p xs = n := by
  rw [lookup] at got
  split at got
  next lt =>
    cases got
    obtain ⟨ok,eq⟩ := pulled ready.1 (n := n) (by rw [neighbors.1]; exact lt)
    exact ⟨⟨ok.1,ok.2.1,Nat.le_trans ok.2.2 (by decide)⟩,by rw [ordinal,ite_eq_left ok.2.2,eq]⟩
  next ge =>
    split at got
    next upper =>
      dsimp only at got
      split at got
      next => cases got
      next large =>
        cases got
        obtain ⟨ok,eq⟩ := pulled ready.2 (n := n-sparse) (by
          rw [Series.cardinal]; unfold classes at upper; omega)
        exact ⟨ok,by rw [ordinal,ite_eq_right large,eq,Nat.add_sub_of_le (by omega)]⟩
    next => cases got

theorem read_iff (ready : Ready p) {data tail : Bytes} :
    read p data = some (xs,tail) ↔ Legal 10 1 254 xs ∧ data = put p xs ++ tail := by
  constructor
  · intro run
    obtain ⟨⟨i,rest⟩,first,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,got,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    obtain ⟨ok,eq⟩ := valid ready got
    exact ⟨ok,by rw [put,eq]; exact ((Reserve.exact fits.1).mp first).2⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨lt,eq,_⟩ := rank_exact ready ok
    simp [read,put,Reserve.recover fits.1 lt,eq]

end RCompress.PrefixCode.Threshold.Mixed
