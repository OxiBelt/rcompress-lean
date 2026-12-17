import RCompress.Formats.Shared.Search.Share.FixedClassCharge

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

inductive Path where
  | scan
  | post
  | project
  deriving BEq, DecidableEq, Repr

abbrev Selection := Job → Path
abbrev Strategy := Bank → Nat → List Job → Selection

def static (side : Path) : Strategy := fun _ _ _ _ => side
def smaller : Strategy := fun b _ _ j =>
  if b.size ≤ j.rows.length then .post else .project

def Path.compile (b : Bank) (j : Job) (dir : WordTable) : Path → Bytes → Option Nat
  | .scan => product b j.shape.family j.rows
  | .post =>
    let index := ranks j.rows
    byWord b j.shape.family index
  | .project => byRank b.size dir j.shape.family j.rows

theorem solve (b : Bank) (j : Job) (dir : WordTable) (p : Path)
    (ready : p = .project → dir = b.compile j.shape.family) (core : Bytes) :
    Minimum (Path.compile b j dir p core) (Produces b j.shape.family j.rows core) := by
  cases p with
  | scan => exact productSpec b _ _ _
  | post => exact wordSpec b _ _ _
  | project =>
    rw [ready rfl]
    exact rankSpec b _ _ _

theorem kernel (b : Bank) (j : Job) (dir : WordTable) (p : Path)
    (ready : p = .project → dir = b.compile j.shape.family) (reference : Side) :
    Path.compile b j dir p = (arrange reference b j).run := by
  funext out
  exact (solve b j dir p ready out).same (arrangeSpec reference b j out)

def active (choose : Selection) (js : List Job) :=
  js.any fun j => decide (choose j = .project)

theorem uses {choose : Selection} {js : List Job} :
    active choose js ↔ ∃ j ∈ js, choose j = .project := by
  simp [active]

def shared (b : Bank) (n : Nat) (f : Family) (choose : Selection) (js : List Job) : WordTable :=
  if f.extent n > 0 ∧ active choose js then b.compile f else ∅

theorem available (b : Bank) (n : Nat) (f : Family) (choose : Selection)
    {js : List Job} {j : Job} (mem : j ∈ members js f)
    (nonempty : j.shape.family.extent n ≠ 0) (enabled : choose j = .project) :
    shared b n f choose (members js f) = b.compile j.shape.family := by
  have use : active choose (members js f) := uses.mpr ⟨j,mem,enabled⟩
  have eq := (byKey.mp mem).2
  rw [← eq] at use ⊢
  rw [shared,ite_eq_left ⟨Nat.pos_of_ne_zero nonempty,use⟩]

end RCompress.Shared.Search.Share
