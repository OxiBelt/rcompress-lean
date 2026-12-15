import RCompress.Formats.Container.TileRank

namespace RCompress.Container.Tiles.Register

def lag (n : Nat) := state (n-3)

theorem current (n : Nat) : (lag n).three = count n := by
  rcases n with _|⟨_|⟨_|n⟩⟩ <;> rfl

theorem high : count 103 < 2^64 ∧ 2^64 < count 104 := by
  decide +kernel

theorem monotone {i j : Nat} (le : i ≤ j) : count i ≤ count j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (next _)

theorem bound {n : Nat} (ok : n ≤ 103) : count n < 2^64 := Nat.lt_of_le_of_lt (monotone ok) high.1

theorem required {n : Nat} (big : 104 ≤ n) : 2^64 < count n :=
  Nat.lt_of_lt_of_le high.2 (monotone big)

theorem lookahead (n : Nat) : (state n).three < 2^64 ↔ n ≤ 100 := by
  change count (n+3) < 2^64 ↔ _
  by_cases h : n ≤ 100
  · exact iff_of_true (bound (by omega)) h
  · exact iff_of_false (Nat.not_lt_of_ge (Nat.le_of_lt (required (by omega)))) h

abbrev Lane := BitVec 64

structure Counts where
  a : Lane
  b : Lane
  c : Lane
  d : Lane
  deriving BEq, Repr

def pack (v : Window) : Counts :=
  ⟨BitVec.ofNat 64 v.here,BitVec.ofNat 64 v.one,BitVec.ofNat 64 v.two,BitVec.ofNat 64 v.three⟩

def shift (n : Nat) (x : Counts) :=
  if n < 3 then x else Counts.mk x.b x.c x.d (x.d+(x.a+x.a))

theorem shifted (n : Nat) :
    shift n (pack (lag n)) = pack (lag (n+1)) := by
  rcases n with _|⟨_|⟨_|n⟩⟩
  · rfl
  · rfl
  · rfl
  · change shift (n+3) (pack (state n)) = pack (state (n+1))
    rw [shift,ite_eq_right (by omega),state]
    simp only [pack,Window.step,Nat.two_mul,BitVec.ofNat_add]

end RCompress.Container.Tiles.Register

namespace RCompress.Container.Tiles.Register

structure Live where
  extent : Nat
  value : Lane
  counts : Counts
  deriving BEq, Repr

def expected (xs : Word) : Live :=
  ⟨span xs,BitVec.ofNat 64 (rank xs),pack (lag (span xs))⟩

def advance (z : Live) : Live :=
  ⟨z.extent+1,z.value,shift z.extent z.counts⟩

def step (z : Live) : Tile → Live
  | none => advance z
  | some hidden =>
    let prior := advance (advance (advance z))
    let extra := if hidden then z.counts.d else 0
    { advance prior with value := prior.counts.d + extra + z.value }

theorem lane (n : Nat) :
    (pack (lag n)).d = BitVec.ofNat 64 (count n) := by rw [pack,current]

theorem exact_step (xs : Word) (t : Tile) :
    step (expected xs) t = expected (t::xs) := by
  cases t with
  | none => simp [step,advance,expected,span,rank,shifted]
  | some b =>
    cases b <;> simp only [step,advance,expected,span,rank,shifted,lane,BitVec.ofNat_add,
      Bool.toNat_true,Bool.toNat_false,Nat.one_mul,Nat.zero_mul,↓reduceIte,Bool.false_eq_true]
    all_goals rfl

def start := expected []

def take (z : Live) (t : Tile) :=
  let u := step z t
  if u.extent ≤ 103 then some u else none

def save (xs : Word) := xs.foldlM take start

theorem streaming (xs ys : Word) :
    xs.foldlM take (expected ys) =
      if span (xs.reverse++ys) ≤ 103 then some (expected (xs.reverse++ys))
      else if xs.isEmpty then some (expected ys) else none := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldlM_cons,take,exact_step,List.reverse_cons,List.append_assoc,List.singleton_append]
    have len : (expected (a::ys)).extent = span (a::ys) := rfl
    by_cases fits : span (a::ys) ≤ 103
    · rw [ite_eq_left (by rwa [len]),Option.bind_eq_bind,Option.bind_some,ih]
      cases xs <;> simp [fits]
    · have no : ¬span (xs.reverse++a::ys) ≤ 103 := by rw [span_append];omega
      rw [ite_eq_right (by rwa [len]),ite_eq_right no]
      rfl

end RCompress.Container.Tiles.Register

namespace RCompress.Container.Tiles.Register

theorem fits (xs : Word) :
    save xs = if span xs ≤ 103 then some (expected xs.reverse) else none := by
  rw [save,start,streaming,List.append_nil,span_reverse]
  split
  · rfl
  next no => cases xs with
    | nil => contradiction
    | cons => rfl

theorem output {xs : Word} {z : Live} (ok : save xs = some z) :
    z.extent = span xs ∧ z.extent ≤ 103 ∧ z.value.toNat = (Snapshot.save xs).id ∧
      z.counts.d.toNat = count (span xs) := by
  rw [fits] at ok
  split at ok
  next le =>
    cases ok
    have small := bound le
    have copy := range xs.reverse
    rw [span_reverse] at copy
    rw [Snapshot.reverse]
    simp only [expected,Snapshot.ideal,span_reverse,lane,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_trans copy small)]
    exact ⟨trivial,le,trivial,trivial⟩
  next => contradiction

theorem restore {xs : Word} {z : Live} (ok : save xs = some z) :
    Snapshot.load z.extent z.value.toNat = some xs := by
  obtain ⟨len,_,val,_⟩ := output ok
  rw [len,val,Snapshot.direct]

theorem optimal (p : Policy) (s : Brotli.Standard) {n : Nat} (ok : Room n) :
    Sufficient p s n (2^64) ↔ n ≤ 103 := by
  rw [minimum p s ok]
  by_cases le : n ≤ 103
  · exact iff_of_true (Nat.le_of_lt (bound le)) le
  · exact iff_of_false (Nat.not_le_of_lt (required (by omega))) le

end RCompress.Container.Tiles.Register
