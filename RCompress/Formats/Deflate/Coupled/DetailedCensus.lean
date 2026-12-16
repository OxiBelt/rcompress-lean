import RCompress.Cost.FloorCensus

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

/-- Number of slots outside long zero runs, allowing six for every 16
    and charging the extra nine positions of 17 to its own counter. -/
def quota (s : Totals) (j : Nat) := s.direct+6*s.repeats+s.zeros+9*j

def Tile (p w n : Nat) (s : Totals) (j : Nat) :=
  0 < n ∧ (j ≤ s.zeros ∧ (w = 0 → s.direct = 0)) ∧ n ≤ quota s j + 138*s.longs ∧
  (0 < w → s.longs = 0) ∧ (0 < w → w ≠ p → 0 < s.direct) ∧
  (0 < p → w = 0 → n = 1 → j < s.zeros)

inductive Cover : Nat → List Nat → Totals → Nat → Prop where
  | nil (p) : Cover p [] {} 0
  | step {p w n s j xs t k} : Tile p w n s j → Cover w xs t k →
      Cover p (List.replicate n w ++ xs) (s.plus t) (j+k)

theorem item {m : Metadata} {prev : Option Nat} {w n : Nat} {bs : Bits}
    (ok : RunSpec m.alphabet prev w n bs) :
    ∃ s j, First (Floor.prices m) prev w n bs.length s ∧
      Tile (prev.getD 0) w n s j ∧ s.bill (Floor.prices m)+3*j ≤ bs.length := by
  cases ok with
  | @direct w bits small code =>
    obtain ⟨live,eq⟩ := active (m := m) code
    have enabled := (m.alphabet.encoding.mp code).1
    by_cases zero : w = 0
    · subst w
      have z : 0 < (Floor.prices m).small ∧ (Floor.prices m).small ≤ atIndex m 0 :=
        shortest (m := m) (js := [0,17]) (by simp) enabled
      refine ⟨{zeros := 1},0,?_,?_,?_⟩
      · constructor <;> simp [Totals.bill,Totals.live] <;> omega
      · simp [Tile,quota] <;> omega
      · simp [Totals.bill] <;> omega
    · have d : 0 < (Floor.prices m).pos ∧ (Floor.prices m).pos ≤ atIndex m w := by
        simp only [Floor.prices,leaf]
        exact shortest (m := m) (i := w) (js := choices) ((domain w).mpr ⟨by omega,small⟩) enabled
      refine ⟨{direct := 1},0,?_,?_,?_⟩
      · constructor <;> simp [Totals.bill,Totals.live] <;> omega
      · simp [Tile,quota] <;> omega
      · simp [Totals.bill] <;> omega
  | same prev code extra =>
    obtain ⟨live,eq⟩ := active (m := m) code
    obtain ⟨cap,rfl⟩ := field_iff.mp extra
    rw [List.length_append,low_length]
    refine ⟨{repeats := 1},0,?_,?_,?_⟩
    · constructor <;> simp [Totals.bill,Totals.live,Floor.prices,prev] <;> omega
    · simp [Tile,quota,prev] <;> omega
    · simp [Totals.bill,Floor.prices] <;> omega
  | small code extra =>
    obtain ⟨live,eq⟩ := active (m := m) code
    obtain ⟨cap,rfl⟩ := field_iff.mp extra
    have z : 0 < (Floor.prices m).small ∧ (Floor.prices m).small ≤ atIndex m 17 :=
      shortest (m := m) (js := [0,17]) (by simp) ((m.alphabet.encoding.mp code).1)
    rw [List.length_append,low_length]
    refine ⟨{zeros := 1},1,?_,?_,?_⟩
    · constructor <;> simp [Totals.bill,Totals.live] <;> omega
    · simp [Tile,quota] <;> omega
    · simp [Totals.bill] <;> omega
  | large code extra =>
    obtain ⟨live,eq⟩ := active (m := m) code
    obtain ⟨cap,rfl⟩ := field_iff.mp extra
    rw [List.length_append,low_length]
    refine ⟨{longs := 1},0,?_,?_,?_⟩
    · constructor <;> simp [Totals.bill,Totals.live,Floor.prices] <;> omega
    · simp [Tile,quota] <;> omega
    · simp [Totals.bill,Floor.prices] <;> omega

theorem detail {m : Metadata} {prev : Option Nat} {xs : List Nat} {bs : Bits}
    (path : Widths m.alphabet prev xs bs) :
    ∃ s j, Bill (Floor.prices m) prev xs bs.length s ∧ Cover (prev.getD 0) xs s j ∧
      s.bill (Floor.prices m)+3*j ≤ bs.length := by
  induction path with
  | done =>
    refine ⟨{},0,?_,.nil _,by simp [Totals.bill]⟩
    constructor <;> simp [Totals.bill,Totals.live,Floor.support,width]
  | step run _ ih =>
    obtain ⟨s,j,f,c,a⟩ := item (m := m) run
    obtain ⟨t,k,g,d,b⟩ := ih
    rw [List.length_append]
    refine ⟨_,_,Floor.step f g,.step c d,?_⟩
    simp only [Totals.plus,Totals.bill,Nat.add_mul] at a b ⊢
    omega

theorem Cover.count {p : Nat} {xs : List Nat} {s : Totals} {j : Nat}
    (h : Cover p xs s j) :
    j ≤ s.zeros ∧ xs.length ≤ quota s j + 138*s.longs := by
  induction h with
  | nil => simp [quota]
  | step f _ ih =>
    simp only [Tile,quota,Totals.plus,List.length_append,List.length_replicate] at f ih ⊢
    omega

end RCompress.Deflate.Coupled.Band
