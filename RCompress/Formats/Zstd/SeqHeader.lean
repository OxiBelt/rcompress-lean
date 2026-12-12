import RCompress.Formats.Zstd.Encode
import RCompress.Formats.Zstd.FSE.Description

namespace RCompress.Zstd.Seq
open Wire FSE

/-- Number of sequences. Only byte zero selects the no-sequences
    production. Non-minimal positive two-byte encodings are accepted. -/
inductive Amount : Nat → Bytes → Prop where
  | small {x b} : x < 128 → LEField 1 x b → Amount x b
  | medium {x y a b} : 128 ≤ x → x < 255 → 0 < (x-128)*256 + y →
    LEField 1 x a → LEField 1 y b → Amount ((x-128)*256 + y) (a ++ b)
  | large {y a b} : LEField 1 255 a → LEField 2 y b → Amount (32512+y) (a ++ b)

def readAmount (xs : Bytes) : Option (Nat × Bytes) := do
  let (x,r) ← readLittle 1 xs
  if x < 128 then return (x,r)
  if x = 255 then
    let (y,tail) ← readLittle 2 r
    return (32512+y,tail)
  else
    let (y,tail) ← readLittle 1 r
    let n := (x-128)*256+y
    if n = 0 then none else some (n,tail)

def writeAmount (n : Nat) : Bytes :=
  if n < 128 then little 1 n
  else if n < 32512 then little 1 (128+n/256) ++ little 1 (n%256)
  else little 1 255 ++ little 2 (n-32512)

variable {xs tail : Bytes} {n : Nat}

theorem amount_spec (ok : n < 98048) : Amount n (writeAmount n) := by
  rw [writeAmount]
  split
  next lt => exact .small lt (leField_iff.mpr ⟨by omega,rfl⟩)
  next =>
    split
    next =>
      have e : (128+n/256-128)*256+n%256 = n := by omega
      have h := Amount.medium (x := 128+n/256) (y := n%256) (by omega) (by omega)
        (by omega) (leField_iff.mpr ⟨by omega,rfl⟩) (leField_iff.mpr ⟨by omega,rfl⟩)
      rwa [e] at h
    next =>
      have h := Amount.large (y := n-32512) (leField_iff.mpr ⟨by decide,rfl⟩)
        (leField_iff.mpr ⟨by omega,rfl⟩)
      rwa [Nat.add_sub_of_le (by omega)] at h

theorem Amount.read (spec : Amount n xs) (tail : Bytes) :
    readAmount (xs ++ tail) = some (n,tail) := by
  cases spec with
  | small lt x =>
    obtain ⟨fit,rfl⟩ := leField_iff.mp x
    simp [readAmount,readLittle_emit fit,lt]
  | @medium x y _ _ lo hi pos a b =>
    obtain ⟨f,rfl⟩ := leField_iff.mp a
    obtain ⟨g,rfl⟩ := leField_iff.mp b
    simp [readAmount, readLittle_emit f, readLittle_emit g, Nat.not_lt.mpr lo,
      Nat.ne_of_lt hi]
    omega
  | large a b =>
    obtain ⟨f,rfl⟩ := leField_iff.mp a
    obtain ⟨g,rfl⟩ := leField_iff.mp b
    simp [readAmount,readLittle_emit f,readLittle_emit g]

theorem amount_iff : readAmount xs = some (n,tail) ↔
    ∃ front, Amount n front ∧ xs = front ++ tail := by
  constructor
  · intro e
    obtain ⟨⟨x,r⟩,hx,run⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨fit,rfl⟩ := readLittle_iff.mp hx
    dsimp only at run
    split at run
    next lt =>
      cases run
      exact ⟨_, .small lt (leField_iff.mpr ⟨fit,rfl⟩),rfl⟩
    next high =>
      split at run
      next eq =>
        subst x
        obtain ⟨⟨y,t⟩,read,done⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨f,rfl⟩ := readLittle_iff.mp read
        cases done
        exact ⟨_,.large (leField_iff.mpr ⟨fit,rfl⟩) (leField_iff.mpr ⟨f,rfl⟩),
          (List.append_assoc ..).symm⟩
      next other =>
        obtain ⟨⟨y,t⟩,read,done⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨f,rfl⟩ := readLittle_iff.mp read
        dsimp only at done
        split at done
        next => contradiction
        next nonzero =>
          cases done
          exact ⟨_,.medium (x := x) (y := y) (by omega) (by omega) (by omega)
            (leField_iff.mpr ⟨fit,rfl⟩) (leField_iff.mpr ⟨f,rfl⟩),(List.append_assoc ..).symm⟩
  · rintro ⟨_,h,rfl⟩
    exact h.read _

structure Column where
  predefined : Table
  logMax : Nat
  size : Nat

def ll : Column := ⟨llTable,9,36⟩
def ofc : Column := ⟨ofTable,8,32⟩
def ml : Column := ⟨mlTable,9,53⟩

inductive ColumnSpec (config : Column) (prior : Option Table) : Nat → Table → Bytes → Prop where
  | predefined : ColumnSpec config prior 0 config.predefined []
  | rle {x bs} : x < config.size → LEField 1 x bs → ColumnSpec config prior 1 (Table.rle x) bs
  | normalized {d bs} : DescriptionSpec config.logMax config.size d bs →
    ColumnSpec config prior 2 (build d.log d.weights) bs
  | keep {t} : prior = some t → ColumnSpec config prior 3 t []

def readColumn (col : Column) (prior : Option Table) (mode : Nat) (xs : Bytes) :
    Option (Table × Bytes) :=
  match mode with
  | 0 => some (col.predefined,xs)
  | 1 => do
    let (x,r) ← readLittle 1 xs
    if x < col.size then some (Table.rle x,r) else none
  | 2 => do
    let (d,r) ← readDescription col.logMax col.size xs
    return (build d.log d.weights,r)
  | 3 => prior.map (·,xs)
  | _ => none

theorem column_iff {col : Column} {prior : Option Table} {t : Table} {mode : Nat} :
    readColumn col prior mode xs = some (t,tail) ↔
      ∃ front, ColumnSpec col prior mode t front ∧ xs = front ++ tail := by
  constructor
  · intro e
    unfold readColumn at e
    split at e
    · cases e; exact ⟨_,.predefined,rfl⟩
    · obtain ⟨⟨x,r⟩,read,got⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨fit,rfl⟩ := readLittle_iff.mp read
      dsimp only at got
      split at got
      next lt => cases got; exact ⟨_,.rle lt (leField_iff.mpr ⟨fit,rfl⟩),rfl⟩
      next => contradiction
    · obtain ⟨⟨d,r⟩,read,got⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_,h,rfl⟩ := description_iff.mp read
      cases got
      exact ⟨_,.normalized h,rfl⟩
    · obtain ⟨_,p,done⟩ := Option.map_eq_some_iff.mp e
      cases done
      exact ⟨_,.keep p,rfl⟩
    · contradiction
  · rintro ⟨_,spec,rfl⟩
    cases spec with
    | predefined => rfl
    | rle lt bytes =>
      obtain ⟨fit,rfl⟩ := leField_iff.mp bytes
      simp [readColumn,readLittle_emit fit,lt]
    | normalized h => simp [readColumn,h.read]
    | keep eq => simp [readColumn,eq]

end RCompress.Zstd.Seq
