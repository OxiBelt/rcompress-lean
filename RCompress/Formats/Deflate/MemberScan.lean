import RCompress.Cost.MemberLower

namespace RCompress.Deflate.Collect

def gather (budget : Nat) : Nat → Nat → Cursor → List Entry → Option (List Entry)
  | 0,_,c,acc => if c.bytes = [] then some acc.reverse else none
  | fuel+1,k,c,acc => do
    if c.bytes = [] then return acc.reverse
    let (f,next) ← member budget k c
    gather budget fuel (k-f.info.length) next (f::acc)

def file (k : Nat) (bs : Bytes) :=
  if bs = [] then none else
    let n := bs.length
    gather (8*n) (n/20) k (begin bs) []

variable {budget fuel k : Nat} {bs x : Bytes} {acc out fs : List Entry}

theorem sound (limit : 8*bs.length ≤ budget) (got : gather budget fuel k (begin bs) acc = some out) :
    ∃ fs x, Series fs x bs ∧ x.length ≤ k ∧ out = acc.reverse++fs := by
  induction fuel generalizing bs acc k with
  | zero =>
    rw [gather] at got
    split at got
    next e => change bs = [] at e;subst bs;cases got;exact ⟨_,_,.empty,Nat.zero_le _,(List.append_nil _).symm⟩
    next => contradiction
  | succ fuel ih =>
    rw [gather] at got
    split at got
    next e =>
      change bs = [] at e
      subst bs;cases got;exact ⟨_,_,.empty,Nat.zero_le _,(List.append_nil _).symm⟩
    next =>
      obtain ⟨⟨f,c⟩,hit,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨sync,⟨h,valid,rfl⟩,x,ok,le⟩ := (member_iff limit).mp hit
      rw [List.length_append] at limit
      rw [sync] at more
      obtain ⟨_,_,tail,cap,eq⟩ := ih (by omega : 8*c.bytes.length ≤ budget) more
      rw [ok.1] at cap
      change _ ≤ k-x.length at cap
      exact ⟨_,_,.cons ⟨ok,_,valid,rfl⟩ tail,by rw [List.length_append];omega,by simpa using eq⟩

theorem scan (ok : Series fs x bs) (size : x.length ≤ k)
    (limit : 8*bs.length ≤ budget) (slots : fs.length ≤ fuel) (acc : List Entry) :
    gather budget fuel k (begin bs) acc = some (acc.reverse++fs) := by
  induction ok generalizing k fuel acc with
  | empty => cases fuel <;> simp [gather,begin]
  | @cons f fs x y a b first tail ih =>
    cases fuel with
    | zero => simp at slots
    | succ n =>
      have nonempty : a++b ≠ [] := by
        have := first.size
        exact List.ne_nil_of_length_pos (by rw [List.length_append];omega)
      rw [List.length_append] at size
      obtain ⟨h,valid,eq⟩ := first.header
      have hit : member budget k (begin (a++b)) = some (f,begin b) :=
        (member_iff limit).mpr ⟨rfl,⟨h,valid,by rw [eq];rfl⟩,x,first.payload,by omega⟩
      rw [List.length_append] at limit
      rw [List.length_cons] at slots
      have next := ih (k := k-f.info.length) (fuel := n) (by rw [first.length];omega)
        (by omega) (by omega) (f::acc)
      change (begin (a++b)).bytes ≠ [] at nonempty
      simp only [gather,nonempty,↓reduceIte,hit,Option.bind_eq_bind,Option.bind_some,
        next,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem file_iff : file k bs = some fs ↔
    bs ≠ [] ∧ ∃ x, Series fs x bs ∧ x.length ≤ k := by
  rw [file]
  split
  next e => simp [e]
  next ne =>
    constructor
    · intro h
      obtain ⟨_,_,valid,le,rfl⟩ := sound (Nat.le_refl _) h
      exact ⟨ne,_,valid,le⟩
    · rintro ⟨_,_,valid,le⟩
      have bound := valid.ceiling
      exact scan valid le (Nat.le_refl _) (by omega) []

theorem admission (k : Nat) (bs : Bytes) :
    (∃ fs, file k bs = some fs) ↔ ∃ xs, Gzip.decode k bs = some xs := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨ne,_,valid,le⟩ := file_iff.mp hit
    exact ⟨_,Gzip.decode_iff.mpr ⟨le,ne,valid.input⟩⟩
  · rintro ⟨_,hit⟩
    obtain ⟨le,ne,valid⟩ := Gzip.decode_iff.mp hit
    obtain ⟨_,ok⟩ := accepts valid
    exact ⟨_,file_iff.mpr ⟨ne,_,ok,le⟩⟩

end RCompress.Deflate.Collect
