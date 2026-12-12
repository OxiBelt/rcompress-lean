import RCompress.Formats.Alphabet

/-! RFC 1951 §3.2.7. Decode one combined literal/length and distance
    width vector. The previous width is never reset at the split. -/
namespace RCompress.Deflate.Dynamic
open Wire

structure Run where
  symbol : Nat
  extra : Nat
  deriving Repr, DecidableEq, BEq

def countBits (s : Nat) :=
  if s = 16 then 2 else if s = 17 then 3 else if s = 18 then 7 else 0

def Run.count (r : Run) :=
  if r.symbol < 16 then 1 else if r.symbol = 18 then r.extra+11 else r.extra+3

def Run.value (r : Run) (prev : Option Nat) :=
  if r.symbol < 16 then r.symbol else if r.symbol = 16 then prev.getD 0 else 0

def Run.enabled (r : Run) (prev : Option Nat) :=
  r.symbol ≤ 18 ∧ (r.symbol ≠ 16 ∨ prev ≠ none)

instance (r : Run) (prev : Option Nat) : Decidable (r.enabled prev) := by
  unfold Run.enabled
  infer_instance

def Run.Valid (r : Run) (a : Alphabet) (prev : Option Nat) : Prop :=
  a.active r.symbol ∧ r.enabled prev ∧ r.extra < 2^countBits r.symbol

def Run.bits (r : Run) (a : Alphabet) :=
  a.word r.symbol ++ low (countBits r.symbol) r.extra

theorem Run.positive (r : Run) : 0 < r.count := by
  unfold count
  split <;> first | omega | (split <;> omega)

theorem Run.max {r : Run} {a : Alphabet} {prev} (ok : r.Valid a prev) : r.count ≤ 138 := by
  obtain ⟨_,_,fit⟩ := ok
  unfold countBits at fit
  unfold count
  split <;> first | omega | (split <;> split at fit <;>
    first | omega | (split at fit <;> first | omega | (split at fit <;> omega)))

/-- Direct form of the four productions, separate from executable
    classification and the repetition counter. -/
inductive RunSpec (a : Alphabet) (prev : Option Nat) : Nat → Nat → Bits → Prop where
  | direct {w code} : w < 16 → a.shape w code → RunSpec a prev w 1 code
  | same {w x c e} : prev = some w → a.shape 16 c → Field 2 x e →
    RunSpec a prev w (x+3) (c ++ e)
  | small {x c e} : a.shape 17 c → Field 3 x e → RunSpec a prev 0 (x+3) (c ++ e)
  | large {x c e} : a.shape 18 c → Field 7 x e → RunSpec a prev 0 (x+11) (c ++ e)

variable {a : Alphabet} {prev : Option Nat} {r : Run} {w n : Nat} {bs rest : Bits}

theorem Run.spec (ok : r.Valid a prev) : RunSpec a prev (r.value prev) r.count (r.bits a) := by
  obtain ⟨s,x⟩ := r
  obtain ⟨active,⟨cap,old⟩,fit⟩ := ok
  change s ≤ 18 at cap
  change s ≠ 16 ∨ prev ≠ none at old
  change x < 2^countBits s at fit
  have symbol : a.shape s (a.word s) := a.encoding.mpr ⟨active,rfl⟩
  by_cases direct : s < 16
  · have width : countBits s = 0 := by unfold countBits; grind
    rw [width] at fit
    have : x = 0 := by omega
    simpa [value,count,bits,direct,width,low] using RunSpec.direct (prev := prev) direct symbol
  have cases : s = 16 ∨ s = 17 ∨ s = 18 := by omega
  rcases cases with rfl | rfl | rfl
  · obtain ⟨v,rfl⟩ := Option.ne_none_iff_exists'.mp (old.resolve_left (by simp))
    exact .same rfl symbol (field_iff.mpr ⟨fit,rfl⟩)
  · exact .small symbol (field_iff.mpr ⟨fit,rfl⟩)
  · exact .large symbol (field_iff.mpr ⟨fit,rfl⟩)

theorem RunSpec.fields (ok : RunSpec a prev w n bs) :
    ∃ r : Run, r.Valid a prev ∧ w = r.value prev ∧ n = r.count ∧ bs = r.bits a := by
  cases ok with
  | @direct w code small h =>
    obtain ⟨active,rfl⟩ := a.encoding.mp h
    have width : countBits w = 0 := by unfold countBits; grind
    refine ⟨⟨w,0⟩,⟨active,⟨by simpa only using Nat.le_trans (Nat.le_of_lt small) (by decide : 16 ≤ 18),
      Or.inl (show w ≠ 16 by omega)⟩,Nat.two_pow_pos _⟩,?_⟩
    simp [Run.count,Run.bits,Run.value,small,width,low]
  | same before h f =>
    obtain ⟨active,rfl⟩ := a.encoding.mp h
    obtain ⟨fit,rfl⟩ := field_iff.mp f
    subst prev
    exact ⟨⟨16,_⟩,⟨active,⟨by simp,.inr (by simp)⟩,fit⟩,rfl,rfl,rfl⟩
  | small h f =>
    obtain ⟨active,rfl⟩ := a.encoding.mp h
    obtain ⟨fit,rfl⟩ := field_iff.mp f
    exact ⟨⟨17,_⟩,⟨active,⟨by simp,.inl (by simp)⟩,fit⟩,rfl,rfl,rfl⟩
  | large h f =>
    obtain ⟨active,rfl⟩ := a.encoding.mp h
    obtain ⟨fit,rfl⟩ := field_iff.mp f
    exact ⟨⟨18,_⟩,⟨active,⟨by simp,.inl (by simp)⟩,fit⟩,rfl,rfl,rfl⟩

def readRun (a : Alphabet) (prev : Option Nat) (bs : Bits) : Option (Run × Bits) := do
  let (s,t) ← a.parse bs
  let (x,r) ← readLow (countBits s) t
  let run := Run.mk s x
  if run.enabled prev then some (run,r) else none

theorem readRun_iff : readRun a prev bs = some (r,rest) ↔
    r.Valid a prev ∧ bs = r.bits a ++ rest := by
  constructor
  · intro e
    obtain ⟨⟨s,t⟩,head,tail⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨x,u⟩,extra,done⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨active,rfl⟩ := a.parse_iff.mp head
    dsimp only at extra done
    obtain ⟨fit,rfl⟩ := readLow_iff.mp extra
    split at done
    next ok =>
      cases done
      exact ⟨⟨active,ok,fit⟩,(List.append_assoc ..).symm⟩
    next => contradiction
  · rintro ⟨⟨active,ok,fit⟩,rfl⟩
    simp [Run.bits,readRun,a.parse_word active,readLow_emit fit,ok]

end RCompress.Deflate.Dynamic
