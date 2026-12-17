import RCompress.Formats.Brotli.Segmentation.SinglePassCalls
import RCompress.Formats.Brotli.Segmentation.ReadMinimum

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

/-- Compare complete all-unit rewrites after classification.
    The output scratch axis excludes common source and destination,
    flag and width metadata, and network temporaries. -/
inductive Route where
  | sequential | privateLane | staged | terminal
  deriving DecidableEq, BEq, Repr

structure Bill where
  fragments : Nat
  staging : Nat
  span : Nat
  deriving Repr, DecidableEq, BEq

def Bill.beats (p q : Bill) :=
  p.fragments ≤ q.fragments ∧ p.staging ≤ q.staging ∧ p.span ≤ q.span ∧ p ≠ q
instance (p q : Bill) : Decidable (p.beats q) := by unfold Bill.beats;infer_instance

def choices : Rewrite → List Route
  | .ferment => [.sequential,.privateLane,.staged,.terminal]
  | .shift _ => [.sequential,.privateLane,.staged]

def issue (r : Route) (op : Rewrite) (xs : Bytes) :=
  match r with
  | .sequential => applyUnits op true xs
  | .privateLane => vector op true xs
  | .staged => shuffled op true xs
  | .terminal => mixed op true xs

def depth (xs : Bytes) := (account (height xs.length) xs.length).stages

def charge (op : Rewrite) (xs : Bytes) : Route → Bill
  | .sequential => ⟨xs.length,0,(flags op 0 xs).count true⟩
  | .privateLane => ⟨reads op xs,0,depth xs+1⟩
  | .staged => ⟨xs.length,xs.length,depth xs+2⟩
  | .terminal => ⟨xs.length,0,depth xs+1⟩

def frontier (op : Rewrite) (xs : Bytes) :=
  (choices op).filter fun p => !(choices op).any fun q =>
    decide ((charge op xs q).beats (charge op xs p))

theorem frontier_iff {r : Route} {op : Rewrite} {xs : Bytes} :
    r ∈ frontier op xs ↔ r ∈ choices op ∧
    ∀ q ∈ choices op, ¬ (charge op xs q).beats (charge op xs r) := by
  simp [frontier]

theorem executes (r : Route) (op : Rewrite) (xs : Bytes) :
    issue r op xs = applyUnits op true xs := by
  cases r with
  | sequential => rfl
  | privateLane => exact Lane.exact ..
  | staged => exact same op true xs
  | terminal => exact optimized op true xs

theorem stageShift (p : Nat) {xs : Bytes} (nonempty : 0 < xs.length) :
    Route.staged ∈ frontier (.shift p) xs ↔
    xs.length < reads (.shift p) xs ∧ depth xs+2 < (flags (.shift p) 0 xs).count true := by
  have lo := (bounded (.shift p) xs).1
  rw [frontier_iff]
  simp [choices,charge,Bill.beats]
  omega

theorem stageFerment (xs : Bytes) :
    Route.staged ∉ frontier .ferment xs := by
  intro h
  have deny := (frontier_iff.mp h).2 .terminal (by simp [choices])
  simp [charge,Bill.beats] at deny

end Pieces

end Lane

end RCompress.Brotli.Segment
