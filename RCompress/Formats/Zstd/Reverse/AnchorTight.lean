import RCompress.Formats.Zstd.Reverse.AnchorPrice

namespace RCompress.Zstd.Backward.Anchor
open RCompress.Zstd.Seq

def Clear (b : Repeats) (q : Request) :=
  q.literals ≠ 0 ∨ q.distance ≠ b.first ∨ b.first = b.second

instance (b : Repeats) (q : Request) : Decidable (Clear b q) := by unfold Clear;infer_instance

def charge (last : Bool) (v : Nat) := if last then v.log2 else firstPrice v

theorem cost_mono (last : Bool) {x y : Nat} (lo : x ≤ y) : charge last x ≤ charge last y := by
  cases last
  · exact price_mono lo
  · exact log_mono lo

theorem jump (last : Bool) :
    charge last 1 < charge last 2 ∧ charge last 2 = charge last 3 ∧
    charge last 3 < charge last 4 := by cases last <;> decide +kernel

variable {b t : Repeats} {q : Request} {v : Nat} {last : Bool}

theorem alphabet (b : Repeats) (q : Request) : least b q ≤ 3 ∨ least b q = q.distance+3 := by
  unfold least
  dsimp only
  repeat' first | omega | split

theorem category (step : Transition b q.literals v t) (dist : t.first = q.distance)
    (same : charge last v = charge last (least b q)) :
    v = least b q ∨ (v = 3 ∧ least b q = 2) := by
  have bound := minimum (envelope_self b) step dist
  have values := step.values
  have range := alphabet b q
  have positive := positive b q
  have ⟨one,tie,two⟩ := jump last
  by_cases raw : 4 ≤ v
  · by_cases short : least b q ≤ 3
    · have := cost_mono last raw
      have := cost_mono last short
      omega
    · omega
  by_cases eq : least b q = 1
  · rw [eq] at same
    by_cases two : 2 ≤ v
    · have := cost_mono last two
      omega
    · omega
  · omega

theorem necessary (step : Transition b q.literals v t) (dist : t.first = q.distance)
    (same : charge last v = charge last (least b q)) :
    Clear b q ∧ t = Zstd.move b q.distance := by
  have cat := category step dist same
  clear same
  unfold Clear Zstd.move least at *
  cases b
  rcases step with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;>
    simp only at * <;> grind

theorem sufficient (clear : Clear b q) (pos : 0 < q.distance) :
    Transition b q.literals (least b q) (Zstd.move b q.distance) ∧
      (Zstd.move b q.distance).first = q.distance := by
  unfold Clear at clear
  unfold Transition Zstd.move least
  cases b
  simp only
  grind

end RCompress.Zstd.Backward.Anchor
