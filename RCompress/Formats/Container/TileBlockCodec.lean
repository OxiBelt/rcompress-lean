import RCompress.Formats.Container.TileSchedule
import RCompress.Core.Fields

namespace RCompress.Container.Tiles.Blocks.Range
open Wire Aggregate

/-- Rank interval for any consecutive range of uncompressed tile extents. -/
def cardinal (lo hi : Nat) := offset (hi+1)-offset lo
def bits (lo hi : Nat) :=
  let n := cardinal lo hi
  if n ≤ 1 then 0 else (n-1).log2+1

theorem fits (lo hi w : Nat) : cardinal lo hi ≤ 2^w ↔ bits lo hi ≤ w := by
  rw [bits]
  split
  next small => have := Nat.two_pow_pos w;omega
  next large =>
    have h := Nat.log2_lt (k := w) (n := cardinal lo hi-1) (by omega)
    omega

theorem bounded (lo hi : Nat) : cardinal lo hi ≤ 2^(bits lo hi) :=
  (fits ..).mpr (Nat.le_refl _)

theorem cheaper {i j : Nat} (start : i ≤ j) (cap : Nat) : bits j cap ≤ bits i cap := by
  rw [← fits]
  exact Nat.le_trans (Nat.sub_le_sub_left (mono start) _) (bounded i cap)

def Legal (lo hi : Nat) (xs : Word) := lo ≤ span xs ∧ span xs ≤ hi

def send (lo hi : Nat) (xs : Word) :=
  low (bits lo hi) (Aggregate.save xs-offset lo)

def read (lo hi : Nat) (data : Bits) : Option (Word × Bits) := do
  let (i,rest) ← readLow (bits lo hi) data
  let xs ← Aggregate.read hi (offset lo + i)
  return (xs,rest)

variable {lo hi : Nat} {xs : Word} {data tail : Bits}

theorem index (ok : Legal lo hi xs) :
    offset lo ≤ Aggregate.save xs ∧ Aggregate.save xs < offset (hi+1) := by
  obtain ⟨a,b⟩ := bounds xs
  exact ⟨Nat.le_trans (mono ok.1) a,Nat.lt_of_lt_of_le b (mono (Nat.add_le_add_right ok.2 1))⟩

theorem inverse (ok : Legal lo hi xs) (tail : Bits) :
    read lo hi (send lo hi xs ++ tail) = some (xs,tail) := by
  obtain ⟨a,b⟩ := index ok
  have cap := bounded lo hi
  unfold cardinal at cap
  rw [read,send,readLow_emit (by omega)]
  simp only [Option.bind_eq_bind,Option.bind_some,Nat.add_sub_of_le a,
    Aggregate.inverse ok.2,Option.pure_def]

theorem exact :
    read lo hi data = some (xs,tail) ↔ Legal lo hi xs ∧ data = send lo hi xs ++ tail := by
  refine ⟨fun hit => ?_,by rintro ⟨ok,rfl⟩;exact inverse ok _⟩
  rw [read] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
  obtain ⟨⟨i,rest⟩,word,ts,got,eq⟩ := hit
  cases eq
  have small : offset lo+i < offset (hi+1) := by
    apply Nat.lt_of_not_ge
    intro high
    have none := (rejects ..).mpr high
    rw [got] at none;contradiction
  obtain ⟨ys,found,le,id⟩ := onto small
  rw [found] at got
  cases got
  have lower : lo ≤ span xs := by
    apply Nat.le_of_not_gt
    intro bad
    have z := Nat.lt_of_lt_of_le (bounds xs).2 (mono (show span xs+1 ≤ lo from bad))
    omega
  refine ⟨⟨lower,le⟩,?_⟩
  rw [send,id,Nat.add_sub_cancel_left]
  exact (readLow_iff.mp word).2

end RCompress.Container.Tiles.Blocks.Range

namespace RCompress.Container.Tiles.Blocks.Range
open Aggregate

theorem hits {lo hi i : Nat} (small : i < cardinal lo hi) :
    let x := (Aggregate.read hi (offset lo+i)).getD []
    Legal lo hi x ∧ Aggregate.save x = offset lo+i := by
  have bound := bounded lo hi
  have top : offset lo+i < offset (hi+1) := by unfold cardinal at small;omega
  obtain ⟨ts,hit,le,eq⟩ := onto top
  simp only [hit,Option.getD_some]
  refine ⟨⟨?_,le⟩,eq⟩
  apply Nat.le_of_not_gt
  intro bad
  have no := Nat.lt_of_lt_of_le (bounds ts).2 (mono (show span ts+1 ≤ lo from bad))
  omega

theorem minimum {lo hi w : Nat} (f : Word → BitVec w)
    (inj : ∀ a b, Legal lo hi a → Legal lo hi b → f a = f b → a = b) :
    bits lo hi ≤ w := by
  rw [← fits]
  by_cases pos : 0 < cardinal lo hi
  · let a := Numbering.numbers (cardinal lo hi) pos
    let word (i : Fin (cardinal lo hi)) := (Aggregate.read hi (offset lo+i.val)).getD []
    apply a.minimum (fun i => (f (word i)).toNat) _ _ (fun i => (f (word i)).isLt)
    intro i j same
    have one := hits i.isLt
    have two := hits j.isLt
    have eq := inj _ _ one.1 two.1 (BitVec.eq_of_toNat_eq same)
    have id := one.2.symm.trans ((congrArg Aggregate.save eq).trans two.2)
    exact Fin.ext (Nat.add_left_cancel id)
  · have := Nat.two_pow_pos w
    omega

end RCompress.Container.Tiles.Blocks.Range

namespace RCompress.Container.Tiles.Blocks
open Wire

abbrev Rule := List Word → Nat

def Valid (start : Rule) (cap : Nat) : List Word → Prop
  | [] => True
  | x::xs => Range.Legal (start xs) cap x ∧ Valid start cap xs

def emit (start : Rule) (cap : Nat) : List Word → Bits
  | [] => []
  | x::xs => emit start cap xs ++ Range.send (start xs) cap x

def read (start : Rule) (cap : Nat) : Nat → Bits → Option (List Word × Bits)
  | 0,bs => some ([],bs)
  | k+1,bs => do
    let (xs,rest) ← read start cap k bs
    let (x,tail) ← Range.read (start xs) cap rest
    return (x::xs,tail)

variable {cap k : Nat} {rule : Rule} {xs : List Word} {bs rest : Bits}

theorem inverse (ok : Valid rule cap xs) (tail : Bits) :
    read rule cap xs.length (emit rule cap xs ++ tail) = some (xs,tail) := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,emit,List.append_assoc,read,ih ok.2]
    simp only [Option.bind_eq_bind,Option.bind_some,Range.inverse ok.1,Option.pure_def]

theorem exact : read rule cap k bs = some (xs,rest) ↔
    Valid rule cap xs ∧ xs.length = k ∧ bs = emit rule cap xs ++ rest := by
  refine ⟨fun hit => ?_,by rintro ⟨ok,rfl,rfl⟩;exact inverse ok _⟩
  induction k generalizing xs rest with
  | zero =>
    rw [read] at hit
    cases hit
    exact ⟨trivial,rfl,rfl⟩
  | succ k ih =>
    rw [read] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
    obtain ⟨⟨ys,left⟩,seen,⟨x,tail⟩,last,eq⟩ := hit
    cases eq
    obtain ⟨ok,len,word⟩ := ih seen
    dsimp only at last ⊢
    obtain ⟨one,ending⟩ := Range.exact.mp last
    exact ⟨⟨one,ok⟩,by simp [len],by rw [emit,word,ending,List.append_assoc]⟩

end RCompress.Container.Tiles.Blocks

namespace RCompress.Container.Tiles.Blocks
open Wire

def fixed : Rule := fun _ => 1

theorem lengths (cap : Nat) (gs : List Word) :
    (emit fixed cap gs).length = gs.length*Range.bits 1 cap := by
  induction gs with
  | nil => simp [emit]
  | cons x xs ih =>
    rw [emit,List.length_append,ih,List.length_cons,Nat.succ_mul,Range.send,low_length]
    rfl

theorem allowed {cap : Nat} {gs : List Word} :
    Valid fixed cap gs ↔ ∀ g ∈ gs, 0 < span g ∧ span g ≤ cap := by
  induction gs with
  | nil => simp [Valid]
  | cons x xs ih =>
    rw [Valid,List.forall_mem_cons,ih]
    rfl

theorem fixed_minimum {cap : Nat} {gs : List Word} (ts : Word)
    (ok : Valid fixed cap gs) (flat : gs.flatten = ts) :
    (emit fixed cap (pack cap ts)).length ≤ (emit fixed cap gs).length := by
  rw [lengths,lengths,optimal cap ts]
  exact Nat.mul_le_mul_right _ (minimum (fun g mem => ((allowed.mp ok) g mem).2) flat)

def load (rule : Rule) (cap n : Nat) (bs : Bits) :=
  (read rule cap n bs).map fun (gs,rest) => (gs.flatten,rest)

theorem roundtrip {cap : Nat} (ok : 4 ≤ cap) (ts : Word) (tail : Bits) :
    load fixed cap (scan cap ts).blocks (emit fixed cap (pack cap ts) ++ tail) =
      some (ts,tail) := by
  rw [load,← optimal,inverse (allowed.mpr (admissible ok ts))]
  simp [lossless]

end RCompress.Container.Tiles.Blocks
