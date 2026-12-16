import RCompress.Algorithms.Waves.ProbeStrategies

namespace RCompress.LZ.Wave.Joint.Probe

def choose (n h a : Nat) := if h ≤ n*a then Tree.inspect n else Tree.priceFirst n

def Regret (h a : Nat) {n : Nat} (t : Tree n) (x : Input n) := loss h a x (t.path x)

variable (h a : Nat) {n : Nat}

theorem correct (n : Nat) : (choose n h a).Exact := by
  rw [choose]
  split
  · exact Tree.inspect_exact _
  · exact Tree.priceFirst_exact _

theorem upper (x : Input n) :
    Regret h a (choose n h a) x ≤ min h (n*a) := by
  rw [Regret,choose]
  split
  next low =>
    rw [(Tree.header x).1,Nat.min_eq_left low]
    exact header_upper ..
  next high =>
    rw [(Tree.edge x).1,Nat.min_eq_right (by omega)]
    exact edge_upper ..

theorem sharp (n : Nat) :
    ∃ x : Input n, Regret h a (choose n h a) x = min h (n*a) := by
  obtain ⟨x,lo⟩ := unavoidable h a (correct h a n)
  exact ⟨x,Nat.le_antisymm (upper h a x) lo⟩

theorem minimax {t : Tree n} (ok : t.Exact) :
    ∃ x, ∀ y, Regret h a (choose n h a) y ≤ Regret h a t x := by
  obtain ⟨x,lo⟩ := unavoidable h a ok
  exact ⟨x,fun y => Nat.le_trans (upper h a y) lo⟩

theorem inclusive (x : Input n) :
    cost h a ((choose n h a).path x) ≤ lower h a x + min h (n*a) := by
  have hi := upper h a x
  unfold Regret loss at hi
  omega

end RCompress.LZ.Wave.Joint.Probe
