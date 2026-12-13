import RCompress.Algorithms.TapeCopy
import RCompress.Algorithms.Periodic

namespace RCompress.LZ.Tape

def gather (s : Tape) (d offset : Nat) : List Nat → Bytes
  | [] => []
  | n::ns =>
    (List.range' offset n).map (fun i => s.back (d-i%d)) ++ gather s d (offset+n) ns

def vector (s : Tape) (d n width : Nat) := s.append (gather s d 0 (schedule width n))

structure Engine where
  run : Tape → Nat → Nat → Tape
  sound : ∀ {s w h d}, s.Holds w h → 0 < d → d ≤ w → d ≤ h.length →
    ∀ n, run s d n = s.append (scalar h d n)

variable {s : Tape} {w d : Nat} {h : Bytes}

theorem wave (ok : Holds s w h) (pos : 0 < d) (small : d ≤ w) (le : d ≤ h.length)
    (i : Nat) : s.back (d-i%d) = lane h d i := by
  have := Nat.mod_lt i pos
  rw [ok.back (by omega) (by omega),lane,origin]
  rw [show h.length-(d-i%d) = h.length-d+i%d by omega]

theorem gather_eq (ok : Holds s w h) (pos : 0 < d) (small : d ≤ w) (le : d ≤ h.length)
    (offset : Nat) (ks : List Nat) :
    gather s d offset ks = LZ.gather h d offset ks := by
  induction ks generalizing offset with
  | nil => rfl
  | cons n ks ih =>
    have eq : (fun i => s.back (d-i%d)) = lane h d := funext (wave ok pos small le)
    rw [gather,LZ.gather,eq,ih]

def splitEngine : Engine := ⟨copy,fun ok _ small le => encoded ok small le⟩

def serialEngine : Engine :=
  ⟨serial,fun ok _ small le n => by rw [← switch];exact encoded ok small le n⟩

def vectorEngine (width : Nat) : Engine where
  run s d n := vector s d n width
  sound := by
    intro s w h d ok pos small le n
    rw [vector,gather_eq ok pos small le,← vector_eq_scalar pos le width];rfl

def issue (e : Engine) (p : Limits) (s : Tape) : Token → Option Tape
  | .lit b => some (s.add b)
  | .copy d n =>
    if Range p d n ∧ 0 < d ∧ d ≤ s.available then some (e.run s d n) else none

variable {p : Limits} {t : Token} {u : Tape} {e : Engine}

theorem issue_eq (ok : Holds s p.window h) (e : Engine) (t : Token) :
    issue e p s t = (step? p h t).map s.append := by
  cases t with
  | lit x => simp [issue,step?,append_cons]
  | copy d n =>
    by_cases range : Range p d n
    · rw [issue,step?]
      have avail := ok.can range.1
      have same : (Range p d n ∧ 0 < d ∧ d ≤ s.available) ↔
          (Range p d n ∧ 0 < d ∧ d ≤ h.length) := by rw [avail]
      split
      next yes =>
        have good := same.mp yes
        rw [ite_eq_left good,e.sound ok good.2.1 range.1 good.2.2];rfl
      next no => rw [ite_eq_right (fun h => no (same.mpr h))];rfl
    · simp [issue,step?,range]

theorem issue_iff (ok : Holds s p.window h) :
    issue e p s t = some u ↔ ∃ out, Step p h t out ∧ u = s.append out := by
  rw [issue_eq ok,Option.map_eq_some_iff]
  simp only [step_iff,eq_comm (a := u)]

end RCompress.LZ.Tape
