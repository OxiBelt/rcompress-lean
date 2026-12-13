import RCompress.Algorithms.DualTarget
import RCompress.Algorithms.SupportSearch

namespace RCompress.Brotli.Run.Dual

inductive Mode where
  | once
  | peak
  | target
  deriving Repr, BEq, DecidableEq, Inhabited

def request (need span : Nat) := 32*(need-(2+2*span))-31

def choosing (mode : Mode) (need : Nat) (ws : List Nat) : Policy :=
  match mode with
  | .once => once
  | .peak => peak
  | .target => fun bs => focus bs (request need (span (Aux.trim ws)))

def assess (mode : Mode) (n need : Nat) (ws : List Nat) :=
  test (choosing mode need ws) n ws

theorem permitted (mode : Mode) (need : Nat) (ws : List Nat) :
    Correct (choosing mode need ws) := by
  cases mode with
  | once => exact once_ok
  | peak => exact best_ok
  | target => exact fun bs => (focused bs (request need (span (Aux.trim ws)))).1

theorem threshold {need b m x y : Nat}
    (compare : request need m ≤ x ↔ request need m ≤ y) :
    (need ≤ max b (2+2*m+(x+31)/32) ↔ need ≤ max b (2+2*m+(y+31)/32)) := by
  unfold request at compare;omega

theorem decision (n need : Nat) (ws : List Nat) :
    need ≤ (assess .target n need ws).1 ↔ need ≤ (assess .peak n need ws).1 := by
  have result := (focused (pieces 8 (Aux.trim ws)) (request need (span (Aux.trim ws)))).2.2
  simp only [assess,choosing,test]
  split
  · exact threshold result
  · rfl

end RCompress.Brotli.Run.Dual

namespace RCompress.Brotli.Write.Train.Prune
open PrefixCode
open Run.Dual (assess decision certified permitted)

structure Step where
  skip : Bool
  probes : Nat
  deriving Repr, BEq

def screen (m : Run.Dual.Mode) (hist : List Nat) (e : Entry) (ws : List Nat) : Step :=
  let need := e.total-PM.pathCost hist ws
  if need ≤ floor hist.length then ⟨true,0⟩
  else
    let detail := assess m hist.length need ws
    ⟨decide (need ≤ detail.1),detail.2⟩

def improve (m : Run.Dual.Mode) (hist : List Nat) (e : Entry) (ws : List Nat) :=
  if (screen m hist e ws).skip then e else update hist e ws

variable {n : Nat} {xs ws : List Nat} {e y : Entry} {m : Run.Dual.Mode}

theorem same_skip (hist : List Nat) (e : Entry) (ws : List Nat) :
    (screen .target hist e ws).skip = (screen .peak hist e ws).skip := by
  simp only [screen]
  split
  · rfl
  · simp only [decision]

theorem safe (valid : Model n xs ws)
    (skip : (screen m (histogram n xs) e ws).skip) (hit : quote (histogram n xs) ws = some y) :
    e.total ≤ y.total := by
  obtain ⟨size,fit,full,cover⟩ := valid
  have shape : Match n xs ws y.book := by
    have read := hit
    rw [quote,histogram_size] at read
    obtain ⟨book,issued,found⟩ := Option.bind_eq_some_iff.mp read
    cases found;exact assigned ⟨size,fit,full,cover⟩ issued
  obtain ⟨c,read,same,_⟩ := shape
  have paid : y.data = PM.pathCost (histogram n xs) ws := by
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq;rfl
  change e.total ≤ y.book.bits.length+y.data
  rw [paid]
  simp only [screen,histogram_size] at skip
  split at skip
  · have := (facts read).1
    unfold floor at *
    omega
  · rw [decide_eq_true_eq] at skip
    have best := certified fit full (Nat.le_of_eq size) read same
      (permitted m (e.total-PM.pathCost (histogram n xs) ws) ws)
    unfold assess at skip
    omega

theorem same (m : Run.Dual.Mode) (valid : Model n xs ws) (e : Entry) :
    improve m (histogram n xs) e ws = update (histogram n xs) e ws := by
  rw [improve]
  split
  next skip =>
    rw [update]
    split
    · rfl
    next =>
      split
      next hit => rw [ite_eq_right (Nat.not_lt_of_ge (safe valid skip hit))]
      next => rfl
  next => rfl

end RCompress.Brotli.Write.Train.Prune
