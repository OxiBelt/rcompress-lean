import RCompress.Algorithms.Waves.DirectTable
import RCompress.Algorithms.Waves.RelativeIndex

namespace RCompress.LZ.Wave.Joint.Ring
open Local

variable {σ τ : Type} [DecidableEq σ]

abbrev Store (σ τ : Type) := Recent (List (Row σ τ))

def compute (g : Tariff σ τ) (a : Graph) (w cap i : Nat) (q : Store σ τ) :=
  step g a w cap i (fun j => q.read [] (j-i))

def run (g : Tariff σ τ) (a : Graph) (w cap slots : Nat) : Nat → Store σ τ
  | 0 => Recent.init slots []
  | d+1 =>
    let old := run g a w cap slots d
    old.push (compute g a w cap (a.input.size-d) old)

def meaning (g : Tariff σ τ) (a : Graph) (w cap k : Nat) :=
  solved g a w cap (a.input.size+1-k)

def Enough (a : Graph) (start slots : Nat) :=
  ∀ i, start ≤ i → ∀ t ∈ a.edges i, t.size ≤ slots

variable {g : Tariff σ τ} {a : Graph} {d w cap slots start : Nat} {q : Store σ τ}

theorem correct (room : Enough a start slots) {i : Nat} (lo : start ≤ i)
    (ok : q.Holds slots (a.input.size-i) (meaning g a w cap)) :
    compute g a w cap i q = solved g a w cap i := by
  have eq : expand g a w cap i (fun j => q.read [] (j-i)) =
      expand g a w cap i (solved g a w cap) := by
    rw [expand,expand,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t hit
    have bound := room i lo t hit
    have ⟨_,high,_⟩ := edgeBounds hit
    rw [proposals,proposals]
    have h := ok.fetch (i+t.size-i) (by omega) (by omega) (by omega) []
    rw [meaning,show a.input.size+1-(a.input.size-i+1-(i+t.size-i)) = i+t.size by omega] at h
    simp only [h]
  rw [compute,recurrence,step,step,eq]

end RCompress.LZ.Wave.Joint.Ring

namespace RCompress.LZ.Wave.Joint.Ring
open Local

variable {σ τ : Type} [DecidableEq σ] {g : Tariff σ τ} {a : Graph}
    {w cap start slots d : Nat}

theorem invariant (room : Enough a start slots) (le : d ≤ a.input.size-start) :
    (run g a w cap slots d).Holds slots d (meaning g a w cap) := by
  induction d with
  | zero => exact Recent.empty ..
  | succ d ih =>
    have prior := ih (by omega)
    have ok : (run g a w cap slots d).Holds slots (a.input.size-(a.input.size-d))
        (meaning g a w cap) := by rwa [show a.input.size-(a.input.size-d) = d by omega]
    rw [run,correct room (by omega) ok]
    have new := Recent.append prior
    rw [meaning,show a.input.size+1-(d+1) = a.input.size-d by omega] at new
    exact new

def store (g : Tariff σ τ) (a : Graph) (w cap start slots : Nat) :=
  run g a w cap slots (a.input.size-start)

def initial (g : Tariff σ τ) (a : Graph) (w cap start slots : Nat) :=
  compute g a w cap start (store g a w cap start slots)

def search (g : Tariff σ τ) (a : Graph) (w cap start slots : Nat) :=
  finish g (initial g a w cap start slots)

theorem equal (room : Enough a start slots) :
    initial g a w cap start slots = Joint.initial g a w cap start := by
  rw [initial,initial_eq]
  exact correct room (Nat.le_refl _) (invariant room (Nat.le_refl _))

theorem preserved (room : Enough a start slots) :
    search g a w cap start slots = Joint.search g a w cap start := by
  rw [search,Joint.search,equal room]

theorem allocated (room : Enough a start slots) (g : Tariff σ τ) (w cap : Nat) :
    (store g a w cap start slots).slots.size = slots :=
  (invariant (g := g) (w := w) (cap := cap) room (Nat.le_refl _)).size

theorem defaultSlots (a : Graph) (start : Nat) :
    Enough a start (min (span a) (a.input.size-start)) := by
  intro i live t hit
  have ⟨_,high,short⟩ := edgeBounds hit
  omega

end RCompress.LZ.Wave.Joint.Ring
