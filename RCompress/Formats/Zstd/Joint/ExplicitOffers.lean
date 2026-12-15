import RCompress.Formats.Zstd.Joint.BitSearch
import RCompress.Algorithms.Waves.FilteredTable

namespace RCompress.Zstd.Joined.Offsets
open LZ LZ.Wave Joint RCompress.Zstd.Seq

def price (d : Nat) := (d+3).log2
def weight : Token → Nat
  | .lit _ => 8
  | .copy d _ => price d

variable {d e n : Nat}

theorem ordered (le : price d ≤ price e) : firstPrice (d+3) ≤ firstPrice (e+3) := by
  unfold price at le
  by_cases same : (d+3).log2 = (e+3).log2
  · simp [firstPrice,same]
  · unfold firstPrice updateBits;split <;> split <;> omega

theorem comparable (s : Late) (le : price d ≤ price e) (n : Nat) :
    (move s (.copy d n)).1 = (move s (.copy e n)).1 ∧
      (move s (.copy d n)).2 ≤ (move s (.copy e n)).2 := by
  have before := ordered le
  unfold firstPrice at before
  unfold price at le
  simp only [move,takeMatch,true_and]
  split <;> omega

theorem exact : Simulates machine.tariff (.copy d n) (.copy e n) ↔ price d ≤ price e := by
  constructor
  · intro haveSim
    obtain ⟨o,hit,_,less⟩ := haveSim .raw _ (List.mem_singleton.mpr rfl)
    obtain rfl := List.mem_singleton.mp hit
    simp only [machine,move,takeMatch,Late.done,ite_true,literal] at less
    unfold price
    omega
  · intro le s o hit
    obtain rfl := List.mem_singleton.mp hit
    have ⟨state,cost⟩ := comparable s le n
    exact ⟨_,List.mem_singleton.mpr rfl,state,Nat.add_le_add_right cost 0⟩

theorem consistent : Spans.Consistent price weight := fun _ _ _ x => x

end RCompress.Zstd.Joined.Offsets

namespace RCompress.Zstd.Joined.Offsets
open LZ LZ.Wave Joint

variable {a : Graph} {w cap i : Nat} {t u : Token}

theorem replacement (long : 3 ≤ a.limits.minLength) (one : a.Allowed i t) (two : a.Allowed i u)
    (ok : Replaces (Flat.tariff weight 0) w cap t u) : Replaces machine.tariff w cap t u := by
  obtain ⟨eq,code,le⟩ := ok
  refine ⟨eq,?_,le⟩
  have h := (Joint.additive ..).mp code
  cases t <;> cases u
  case lit.lit x y =>
    have same := (LZ.literal.mp one.1).symm.trans (LZ.literal.mp two.1)
    cases same
    exact fun _ o h => ⟨o,h,rfl,Nat.le_refl _⟩
  case lit.copy =>
    have := (edge_copy.mp two.1).1.2.2.1
    simp only [Token.size] at eq;omega
  case copy.lit =>
    have := (edge_copy.mp one.1).1.2.2.1
    simp only [Token.size] at eq;omega
  case copy.copy d n e m =>
    change n = m at eq
    subst m;exact exact.mpr h

def selector (a : Graph) (length : 3 ≤ a.limits.minLength) (w cap : Nat) :
    Joint.Selector machine.tariff a w cap where
  edges := Spans.edges price a w cap
  allowed _ _ := Spans.usable
  covers _ _ live room := by
    obtain ⟨x,hit,ok⟩ := Spans.covers (w := w) (extra := 0) consistent live room
    exact ⟨x,hit,replacement length (Spans.usable hit).1 live ok⟩

def trimmed (r : Request) :=
  r.work.usingSelector machine.tariff (selector r.work.restricted (Nat.le_refl _) r.width r.work.cap)

theorem preserved {r : Request} (wide : 0 < r.width) {p : Joint.Price} :
    p ∈ (trimmed r).map Solution.price ↔ p ∈ r.solve.map Solution.price :=
  r.work.equal_prices machine.tariff _ wide p

end RCompress.Zstd.Joined.Offsets
