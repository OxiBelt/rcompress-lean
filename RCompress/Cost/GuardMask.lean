import RCompress.Algorithms.GuardClass

namespace RCompress.Deflate.Screen.Residual
open LZ

variable {s t : Meter}

def Band (s : Meter) := 10 ≤ s.n ∧ 81 ≤ s.sum ∧ s.sum ≤ 87

theorem mask (_ok : Form s) (band : Band s) (pos : Nat) :
    reply s pos = true ↔ s.sum ≤ 80+(s.phase+pos)%8 := by
  have many : ¬ s.n ≤ 9 := by unfold Band at band;omega
  simp [reply,check,many]

theorem partialMask (ok : Form s) (band : Band s) :
    reply s (7-s.phase) = true ∧ reply s (8-s.phase) = false := by
  have cap := ok.small
  have off : ¬ reply s (8-s.phase) = true := by
    rw [mask ok band];unfold Band at band;omega
  exact ⟨(mask ok band _).mpr (by unfold Band at band;omega),Bool.eq_false_iff.mpr off⟩

theorem unique (a : Form s) (b : Form t) (band : Band s)
    (equal : ∀ pos, reply s pos = reply t pos) :
    s.sum = t.sum ∧ s.phase = t.phase := by
  have sa := a.small
  have sb := b.small
  obtain ⟨on,off⟩ := partialMask a band
  rw [equal] at on off
  have move : t.sum ≤ 80+(t.phase+(7-s.phase))%8 ∧
      80+(t.phase+(8-s.phase))%8 < t.sum := by
    simp only [reply,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at on
    have notTrue : ¬ reply t (8-s.phase) = true := Bool.eq_false_iff.mp off
    simp only [reply,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at notTrue
    omega
  have phase : s.phase = t.phase := by omega
  have right : Band t := by
    have notTrue : ¬ reply t (8-s.phase) = true := Bool.eq_false_iff.mp off
    simp only [reply,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at notTrue
    unfold Band;omega
  have atEdge (p : Nat) : s.sum ≤ 80+(s.phase+p)%8 ↔ t.sum ≤ 80+(s.phase+p)%8 := by
    rw [← mask a band,equal,phase,mask b right]
  have l := atEdge (s.sum-80+8-s.phase)
  have r := atEdge (t.sum-80+8-s.phase)
  unfold Band at *
  omega

end RCompress.Deflate.Screen.Residual
