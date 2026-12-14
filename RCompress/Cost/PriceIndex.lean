import RCompress.Experiments.PriceFill
import RCompress.Core.Numbering

namespace RCompress.Brotli.Bridge.Spectrum
open Wire PhaseMap

def representative (i : Nat) :=
  if i%3 = 0 then 8*(i/3)
  else if i%3 = 1 then if i/3 = 0 then 2 else 8*(i/3)+4
  else if i/3 = 0 then 7 else 8*(i/3)+6

variable {i k b j : Nat} {rs : List Row}

theorem build (ok : observable i) : Real (representative i) := by
  unfold observable at ok
  rw [representative]
  split
  · rw [show 8*(i/3) = 72+8*(i/3-9) by omega]
    exact leading_coded _
  split
  · split
    · exact done
    · rw [show 8*(i/3)+4 = 36+8*(i/3-4) by omega]
      exact leading_raw _
  split
  · exact last_skip
  · rw [show 8*(i/3)+6 = 14+8*(i/3-1) by omega]
    exact many_skips _

theorem reachable (ok : observable i) : ∃ rs, Universal rs ∧ tag rs = i := by
  obtain ⟨rs,yes,eq⟩ := build ok
  refine ⟨_,yes,?_⟩
  rw [tag,eq]
  unfold observable at ok
  unfold id band representative
  repeat' first | omega | split

def OrdinarySame (a b : List Row) :=
  ∀ w : Window, w.Valid false → (serialize w a).length = (serialize w b).length

theorem tag_iff {a b : List Row} : tag a = tag b ↔ OrdinarySame a b := by
  rw [tag,tag,equivalent]
  constructor
  · intro yes w legal
    have mode : w.large = false := by
      have f := legal.2
      cases v : w.large <;> simp [v] at f ⊢
    rw [← exact_quote,← exact_quote,quoteBytes,quoteBytes,mode]
    exact yes _ (ordinary_width legal mode)
  · intro yes w type
    have emit (num : Nat) (width : (Window.mk num false).wire.length = w)
        (valid : (Window.mk num false).Valid false) :
        octets (w+suffixPrice false a) = octets (w+suffixPrice false b) := by
      have h := yes _ valid
      rw [← exact_quote,← exact_quote,quoteBytes,quoteBytes,width] at h
      exact h
    rcases type with rfl|rfl|rfl
    · exact emit 16 rfl (by simp [Window.Valid])
    · exact emit 18 rfl (by simp [Window.Valid])
    · exact emit 10 rfl (by simp [Window.Valid])

theorem size16 (rs : List Row) :
    (serialize ⟨16,false⟩ rs).length = tag rs / 3 + 1 := by
  rw [← exact_quote,quoteBytes,tag,id,band]
  change octets (1+suffixPrice false rs) = _
  unfold octets
  repeat' first | omega | split

def classes (b : Nat) := b + 1 + (b-4) + (b-9)

def rank (b i : Nat) :=
  if i%3 = 2 then i/3 else
  if i%3 = 1 then if i/3 = 0 then b else b+1+(i/3-4)
  else b+1+(b-4)+(i/3-9)

def unrank (b j : Nat) :=
  if j < b then 3*j+2 else
  if j = b then 1 else
  if j < b+1+(b-4) then 3*(j-(b+1)+4)+1
  else 3*(j-(b+1+(b-4))+9)

def Possible (b i : Nat) := observable i ∧ i/3 < b

theorem dense (ok : Possible b i) :
    rank b i < classes b ∧ unrank b (rank b i) = i := by
  unfold Possible observable at ok
  unfold rank unrank classes
  repeat' first | omega | split

theorem inverse (pos : 0 < b) (lt : j < classes b) :
    Possible b (unrank b j) ∧ rank b (unrank b j) = j := by
  unfold classes at lt
  unfold Possible observable rank unrank
  repeat' first | omega | split

def index (b : Nat) (pos : 0 < b) : Numbering {i : Nat // Possible b i} where
  count := classes b
  positive := by unfold classes;omega
  rank i := rank b i.val
  unrank j := ⟨_,(inverse pos (Nat.mod_lt j (by unfold classes;omega : 0 < classes b))).1⟩
  bound i := (dense i.property).1
  decode i := by
    apply Subtype.ext
    dsimp only
    rw [Nat.mod_eq_of_lt (dense i.property).1]
    exact (dense i.property).2
  encode j lt := by
    dsimp only
    rw [Nat.mod_eq_of_lt lt]
    exact (inverse pos lt).2

end RCompress.Brotli.Bridge.Spectrum
