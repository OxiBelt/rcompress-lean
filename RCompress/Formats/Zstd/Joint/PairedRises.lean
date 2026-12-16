import RCompress.Formats.Zstd.Joint.HeaderResiduals

namespace RCompress.Zstd.Joined.Stored.Pair

/-- Two eight-bit increases. The gap is at least the first threshold. -/
structure Shape where
  first : Nat
  stop : Nat
  pos : 0 < first
  wide : first + first ≤ stop
  deriving Repr

variable (s : Shape)

def bill (n : Nat) :=
  (if s.first ≤ n then 8 else 0) + (if s.stop ≤ n then 8 else 0)

/-- Last visible increase, or zero when no change is visible. -/
def key (h x : Nat) :=
  if s.stop ≤ x+h then s.stop-x
  else if s.first ≤ x+h then s.first-x else 0

def signal (k p : Nat) :=
  (if 0 < k ∧ k ≤ p then 8 else 0) +
  (if s.stop-s.first < k ∧ k ≤ p+(s.stop-s.first) then 8 else 0)

theorem small (h n : Nat) : key s h n ≤ min h (s.stop-n) := by
  have := s.wide
  unfold key
  split <;> try split
  all_goals omega

theorem representative {h k : Nat} (bound : k ≤ min h s.stop) :
    key s h (s.stop-k) = k := by
  unfold key
  rw [ite_eq_left (by omega : s.stop ≤ s.stop-k+h)]
  omega

theorem exact (h x p : Nat) (le : p ≤ h) :
    bill s (x+p) - bill s x = signal s (key s h x) p := by
  have wide := s.wide
  have pos := s.pos
  by_cases seen : s.stop ≤ x+h
  · rw [key,ite_eq_left seen]
    by_cases passed : s.stop ≤ x
    · have z : s.stop-x = 0 := by omega
      simp [bill,signal,z,passed,show s.first ≤ x by omega,
        show s.first ≤ x+p by omega,show s.stop ≤ x+p by omega]
    have last : 0 < s.stop-x ∧ s.stop-x ≤ p ↔ s.stop ≤ x+p := by omega
    have first : s.stop-s.first < s.stop-x ∧ s.stop-x ≤ p+(s.stop-s.first) ↔
        s.first ≤ x+p ∧ x < s.first := by omega
    simp only [signal,last,first,bill,ite_eq_right passed,Nat.add_zero]
    by_cases low : x < s.first
    · simp [low,Nat.not_le.mpr low,Nat.add_comm]
    · have earlier : s.first ≤ x+p := by omega
      simp [low,Nat.le_of_not_gt low,earlier,Nat.add_comm]
  rw [key,ite_eq_right seen]
  have small : ¬s.stop ≤ x+p := by omega
  have old : ¬s.stop ≤ x := by omega
  simp only [bill,ite_eq_right small,ite_eq_right old,Nat.add_zero]
  by_cases live : s.first ≤ x+h
  · rw [ite_eq_left live]
    have first : 0 < s.first-x ∧ s.first-x ≤ p ↔ s.first ≤ x+p ∧ x < s.first := by omega
    have off : ¬s.stop-s.first < s.first-x := by omega
    simp only [signal,first,off,false_and,ite_false,Nat.add_zero]
    by_cases low : x < s.first
    · simp [low,Nat.not_le.mpr low]
    · simp [low,Nat.le_of_not_gt low,show s.first ≤ x+p by omega]
  · have still : ¬s.first ≤ x+p := by omega
    simp [signal,still,live]

theorem final_change {k : Nat} (pos : 0 < k) :
    signal s k (k-1) < signal s k k := by
  have lt : ¬ k ≤ k-1 := by omega
  have w := s.wide
  have := s.pos
  have before : k ≤ k-1+(s.stop-s.first) := by omega
  simp [signal,pos,lt,before]

theorem past {j k : Nat} (lt : j < k) : signal s j (k-1) = signal s j k := by
  simp [signal,show j ≤ k-1 by omega,Nat.le_of_lt lt,
    show j ≤ k-1+(s.stop-s.first) by omega,show j ≤ k+(s.stop-s.first) by omega]

theorem equal {h j k : Nat} (first : j ≤ h) (second : k ≤ h)
    (same : ∀ p ≤ h, signal s j p = signal s k p) : j = k := by
  rcases Nat.lt_trichotomy j k with a|a|a
  · have less := final_change s (show 0 < k by omega)
    rw [← same _ (by omega),← same _ second,past s a] at less
    omega
  · exact a
  · have less := final_change s (show 0 < j by omega)
    rw [same _ (by omega),same _ first,past s a] at less
    omega

end RCompress.Zstd.Joined.Stored.Pair
