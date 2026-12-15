import RCompress.Formats.Container.TileExtent

namespace RCompress.Container.Tiles.Aggregate

/-- First index of extent n, with smaller extents ordered first. -/
def offset : Nat → Nat
  | 0 => 0
  | n+1 => offset n+count n

theorem cost (n : Nat) : 2*offset n + 1 = count (n+3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2*offset (n+1)+1 = count (n+4)
    rw [offset,recurrence]
    omega

theorem mono {n m : Nat} (le : n ≤ m) : offset n ≤ offset m := by
  have h := Register.monotone (Nat.add_le_add_right le 3)
  rw [← cost,← cost] at h
  omega

theorem pos (n : Nat) : 0 < offset (n+1) := by
  have := positive n
  rw [offset]
  omega

def save (xs : Word) := offset (span xs)+(Snapshot.save xs).id

theorem bounds (xs : Word) :
    offset (span xs) ≤ save xs ∧ save xs < offset (span xs+1) := by
  have := (Snapshot.saved xs).2.1
  rw [save,offset]
  omega

def read : Nat → Nat → Option Word
  | 0,i => Snapshot.load 0 i
  | n+1,i => if i < offset (n+1) then read n i
    else Snapshot.load (n+1) (i-offset (n+1))

theorem inverse {xs : Word} {n : Nat} (le : span xs ≤ n) :
    read n (save xs) = some xs := by
  induction n with
  | zero =>
    have z : span xs = 0 := by omega
    rw [read,save,z,offset,Nat.zero_add,← z,Snapshot.direct]
  | succ n ih =>
    rw [read]
    split
    next prev =>
      apply ih
      have := (bounds xs).1
      by_cases small : span xs ≤ n
      · exact small
      · have := mono (n := n+1) (m := span xs) (by omega)
        omega
    next big =>
      have eq : span xs = n+1 := by
        have := (bounds xs).2
        by_cases small : span xs ≤ n
        · have := mono (Nat.add_le_add_right small 1)
          omega
        · omega
      rw [← eq,save,Nat.add_sub_cancel_left,Snapshot.direct]

end RCompress.Container.Tiles.Aggregate

namespace RCompress.Container.Tiles.Aggregate

theorem onto {n i : Nat} (small : i < offset (n+1)) :
    ∃ xs, read n i = some xs ∧ span xs ≤ n ∧ save xs = i := by
  induction n with
  | zero =>
    have le : i < count 0 := by rw [offset,offset] at small;omega
    obtain ⟨xs,hit,size,val⟩ := Snapshot.onto le
    exact ⟨xs,by rw [read,Snapshot.reads,hit],Nat.le_of_eq size,by rw [save,size,offset,val,Nat.zero_add]⟩
  | succ n ih =>
    rw [read]
    split
    next lt =>
      obtain ⟨xs,hit,le,id⟩ := ih lt
      exact ⟨xs,hit,Nat.le_succ_of_le le,id⟩
    next ge =>
      have ok : i-offset (n+1) < count (n+1) := by rw [offset] at small;omega
      obtain ⟨xs,hit,sz,val⟩ := Snapshot.onto ok
      exact ⟨xs,by rw [Snapshot.reads,hit],Nat.le_of_eq sz,by rw [save,sz,val];omega⟩

theorem rejects (n i : Nat) : read n i = none ↔ offset (n+1) ≤ i := by
  cases n with
  | zero => simp [read,Snapshot.rejects,offset]
  | succ n =>
    rw [read]
    split
    next le =>
      obtain ⟨xs,hit,_⟩ := onto le
      rw [hit,show offset (n+1+1) = offset (n+1)+count (n+1) from rfl]
      simp;omega
    next ge =>
      rw [Snapshot.rejects,show offset (n+1+1) = offset (n+1)+count (n+1) from rfl]
      omega

abbrev Family (n : Nat) := {xs : Word // span xs ≤ n}

def back (n i : Nat) : Family n :=
  let xs := (read n i).getD []
  if h : span xs ≤ n then ⟨xs,h⟩ else ⟨[],Nat.zero_le _⟩

theorem decode {xs : Word} {n i : Nat} (hit : read n i = some xs) (le : span xs ≤ n) :
    (back n i).val = xs := by simp [back,hit,le]

def numbers (n : Nat) : Numbering (Family n) where
  count := offset (n+1)
  positive := pos n
  rank v := save v.val
  unrank := back n
  bound v := Nat.lt_of_lt_of_le (bounds v.val).2 (mono (Nat.add_le_add_right v.property 1))
  decode v := Subtype.ext (decode (inverse v.property) v.property)
  encode i ok := by
    obtain ⟨xs,hit,le,eq⟩ := onto ok
    rw [decode hit le,eq]

end RCompress.Container.Tiles.Aggregate

namespace RCompress.Container.Tiles.Aggregate

def Sufficient (p : Policy) (s : Brotli.Standard) (n cap : Nat) :=
  ∃ (code : Family n → Nat) (restore : Nat → Bytes → Bool),
    (∀ v, code v < cap) ∧
    ∀ v tail, restore (code v) tail = Gaps.Accept p s (initial p.profile.convention v.val) tail

theorem fits {n : Nat} (ok : Room n) (x : Family n) : Room (span x.val) := by
  have := x.property
  obtain ⟨a,b⟩ := ok
  constructor <;> omega

theorem minimum (p : Policy) (s : Brotli.Standard) {n cap : Nat} (ok : Room n) :
    Sufficient p s n cap ↔ offset (n+1) ≤ cap := by
  constructor
  · rintro ⟨code,restore,bound,law⟩
    refine (numbers n).minimum code ?_ _ bound
    intro a b eq
    apply Subtype.ext
    apply (universal_tail p s (fits ok a) (fits ok b)).mp
    rw [← law,eq,law]
    exact feasible p s (fits ok b)
  · intro le
    refine ⟨(numbers n).rank,
      fun i => Gaps.Accept p s (initial p.profile.convention ((numbers n).unrank i).val),
      fun v => Nat.lt_of_lt_of_le ((numbers n).bound v) le,?_⟩
    intro v tail
    simp only [Numbering.decode]

theorem limit64 (p : Policy) (s : Brotli.Standard) {n : Nat} (ok : Room n) :
    Sufficient p s n (2^64) ↔ n ≤ 101 := by
  rw [minimum p s ok]
  have a : offset 102 ≤ 2^64 := by decide +kernel
  have b : 2^64 < offset 103 := by decide +kernel
  constructor
  · intro le
    by_cases yes : n ≤ 101
    · exact yes
    have := mono (n := 103) (m := n+1) (by omega)
    omega
  · intro le;exact Nat.le_trans (mono (by omega)) a

theorem extent103 (p : Policy) (s : Brotli.Standard) (w : Nat) :
    Sufficient p s 103 (2^w) ↔ 65 ≤ w := by
  rw [minimum p s (by constructor <;> decide)]
  change offset 104 ≤ 2^w ↔ _
  have a : offset 104 ≤ 2^65 := by decide +kernel
  have b : 2^64 < offset 104 := by decide +kernel
  constructor
  · intro le
    by_cases yes : 65 ≤ w
    · exact yes
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ 64 by omega)
    omega
  · intro le;exact Nat.le_trans a (Nat.pow_le_pow_right (by decide) le)

end RCompress.Container.Tiles.Aggregate
