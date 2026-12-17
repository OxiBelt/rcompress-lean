import RCompress.Formats.Brotli.Snapshots.PairCount

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

def slot (q : State) := 3*q.1 + q.2
def state (i : Nat) : State := (i/3,i%3)
def read (xs : Array Nat) (q : State) := xs[slot q]?.getD 0

theorem fits {q : State} (ok : Valid q) : slot q < 12 ∧ state (slot q) = q := by
  simp only [slot,state,Valid] at ok ⊢
  constructor
  · omega
  · exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem inGrid {i : Nat} (h : i < 12) : Valid (state i) ∧ slot (state i) = i := by
  unfold Valid state slot
  dsimp;omega

def layer (n : Nat) (prev : Array Nat) : Array Nat :=
  (Array.range 12).map fun i => ((edges n (state i)).map (read prev)).sum

def counts : Nat → Array Nat
  | 0 => Array.replicate 12 1
  | n+1 => layer n (counts n)

theorem size (n : Nat) : (counts n).size = 12 := by
  cases n <;> simp [counts,layer]

theorem readLayer (n : Nat) (prev : Array Nat) {q : State} (ok : Valid q) :
    read (layer n prev) q = ((edges n q).map (read prev)).sum := by
  simp [layer,read,(fits ok).1,(fits ok).2]

theorem countsEq (n : Nat) {q : State} (ok : Valid q) : read (counts n) q = mass n q := by
  induction n generalizing q with
  | zero => simp [counts,read,(fits ok).1,start]
  | succ n ih =>
    rw [counts,readLayer n _ ok,advance]
    apply congrArg (List.sum (α := Nat))
    exact List.map_congr_left fun r h => ih (reachable ok h)

def total (n : Nat) := read (counts n) (0,0)

theorem totalEq (n : Nat) : total n = (language n (0,0)).length :=
  countsEq n ⟨by decide,by decide⟩

end RCompress.Brotli.Snapshots
