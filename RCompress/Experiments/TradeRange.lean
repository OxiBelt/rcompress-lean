import RCompress.Cost.TradeFront

namespace RCompress.Brotli.Retention
open Resize

def Legal (ss : List Site) (i d cap j k : Nat) :=
  10 ≤ j ∧ j ≤ cap ∧ Preserves (size i) d (size j) k ss

def Efficient (ss : List Site) (i d cap j k : Nat) :=
  Legal ss i d cap j k ∧
    ∀ u v, Legal ss i d cap u v → size u ≤ size j → v ≤ k → u = j ∧ v = k

def choices (ss : List Site) (i d cap : Nat) :=
  frontier (accumulate (size i) d ss) i d cap

variable {ss : List Site} {i j d cap k : Nat}

theorem admitted :
    Admitted (accumulate (size i) d ss) i d cap j k ↔ Legal ss i d cap j k := by
  rw [Admitted,Legal,accumulate_eq,summarize,Retention.exact]

theorem correct (lo : 10 ≤ i) : (j,k) ∈ choices ss i d cap ↔ Efficient ss i d cap j k := by
  have ok : (accumulate (size i) d ss).Valid (size i) d := by
    rw [accumulate_eq,canonical]
    exact (valid ..).clipped
  rw [choices,frontier_iff ok lo,Minimal,Efficient,admitted]
  refine and_congr_right fun h => ?_
  simp only [admitted,compare h.1]

theorem count (ss : List Site) (i d cap : Nat) : (choices ss i d cap).length ≤ cap-9 :=
  (output_sensitive ..).2

/-- One abstract static site suffices to distinguish all 53
    exponents. Reachability by a finite file is a separate question. -/
def widest := size 62-size 10
def remote : Site := ⟨size 62,size 62+1⟩

theorem sharp : (choices [remote] 10 widest 62).length = 53 := by decide +kernel

def ticket (p : Nat) : Site := ⟨p,2500⟩

/-- With only one observed position the next grid point can overshoot.
    A later word keeps the same earliest position but removes the option. -/
theorem crossing :
    choices [ticket 1800] 10 1000 24 = [(10,1000),(11,208)] ∧
    choices [ticket 1800,ticket 1900] 10 1000 24 = [(10,1000)] := by decide +kernel

end RCompress.Brotli.Retention
