import RCompress.Formats.Zstd.Reverse.CanonicalLinks

namespace RCompress.Zstd.Backward
open LZ

/-- A domain may be an interval or just the distances in the suffix. -/
def InField (p : Nat → Prop) (q : Option Nat) := ∀ d, q = some d → p d

def Cube.Inside (p : Nat → Prop) (q : Cube) :=
  InField p q.first ∧ InField p q.second ∧ InField p q.third

/-- The derived fresh first slot can exceed the domain. It is
    consumed by the next reverse match and never copied forward. -/
def LowerSlots (p : Nat → Prop) (q : Need) :=
  ∀ z, q = some z → InField p z.second ∧ InField p z.third

def Stored (p : Nat → Prop) (k : Packed) :=
  ∀ z tag, k = some (z,tag) → z.Inside p

variable {p : Nat → Prop}

theorem wildcard : InField p none := by simp [InField]
theorem atom {x : Nat} (ok : p x) : InField p (some x) := by simpa [InField]

theorem lower {q : Cube} (ok : q.Inside p) (k : Link) : LowerSlots p (derive q k) := by
  obtain ⟨a,b,c⟩ := ok
  cases k with
  | same => simpa [LowerSlots,derive] using And.intro b c
  | firstPair => simpa [LowerSlots,derive] using And.intro a c
  | lastPair => simpa [LowerSlots,derive] using And.intro c b
  | minus =>
    cases e : q.third with
    | none => simp [LowerSlots,derive,e]
    | some d =>
      by_cases h : 0 < d ∧ fits q.first (d+1)
      · simp [LowerSlots,derive,e,h,b,wildcard]
      · simp [LowerSlots,derive,e,h]

theorem after {q : Packed} (ok : Stored p q) {z : Cube} (h : (expand q).afterLiteral = some z) :
    z.Inside p := by
  cases q with
  | none => contradiction
  | some u =>
    rcases u with ⟨x,k⟩
    obtain rfl := Option.some.inj h
    exact ok _ _ rfl

theorem tail {q : Packed} (ok : Stored p q) : LowerSlots p (expand q).fresh := by
  cases q with
  | none => exact fun _ h => by contradiction
  | some x => exact lower (ok _ _ rfl) _

theorem restrict {d v : Nat} {q : Need} (ok : LowerSlots p q) (hd : p d) {z : Cube}
    (hit : pull 1 d v q = some z) : z.Inside p := by
  obtain ⟨m,code,yes⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,mem,found⟩ := Option.bind_eq_some_iff.mp yes
  have ⟨a,b⟩ := ok _ mem
  have notAbove : m ≠ .previous := by
    unfold select at code
    simp at code
    split at code <;> grind
  change m.pull d y = some z at found
  unfold Move.pull at found
  split at found
  next =>
    cases m with
    | push =>
      simp only at found
      split at found
      · cases found;exact ⟨a,b,wildcard⟩
      contradiction
    | keep => cases found;exact ⟨atom hd,a,b⟩
    | swap => cases found;exact ⟨a,atom hd,b⟩
    | rotate => cases found;exact ⟨a,b,atom hd⟩
    | previous => contradiction
  contradiction

def advance (t : Token) (v : Nat) (z : Packed) := pack (earlier t v (expand z))

theorem advances (t : Token) (v : Nat) (z : Packed) :
    expand (advance t v z) = (expand z).prepend t v := by rw [advance,recover,rebuilt]

def Fits (p : Nat → Prop) : Token → Prop
  | .lit _ => True
  | .copy d _ => p d

theorem preserves {q : Packed} (old : Stored p q) {t : Token} (h : Fits p t) (v : Nat) :
    Stored p (advance t v q) := by
  intro z k eq
  have seen : ((expand q).prepend t v).afterLiteral = some z := by
    rw [← advances,eq];rfl
  cases t with
  | lit b =>
    rw [Boundary.prepend] at seen
    split at seen
    · exact after old seen
    · contradiction
  | copy d n => exact restrict (tail old) (d := d) (v := v) h seen

def openKey : Packed := some (any,.same)

theorem opened (p : Nat → Prop) : Stored p openKey := by
  intro q k eq
  cases eq
  exact ⟨wildcard,wildcard,wildcard⟩

theorem boundary :
    let x := advance (.copy 131071 3) 3 openKey
    x = some (⟨none,none,some 131071⟩,.minus) ∧
    (expand x).fresh = some ⟨some 131072,none,none⟩ := by decide +kernel

end RCompress.Zstd.Backward
