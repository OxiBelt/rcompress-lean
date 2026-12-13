import RCompress.Algorithms.Demand.DemandTrace
import RCompress.Algorithms.Demand.DemandShape

namespace RCompress.LZ.Demand

/-- Every requested cut owned by a token requires its inputs.
    Cuts at token starts belong to the preceding token. -/
def Closed (cap : Nat) (g : Nat → Prop) : Nat → List Token → Prop
  | _, [] => True
  | b, t::ts =>
    (∀ i, b < i → i ≤ b+t.size → g i → ∀ j ∈ (atPos b t i).needs cap, g j) ∧
    Closed cap g (b+t.size) ts

def sweep (cap : Nat) (tasks : Reverse) (roots : Set) :=
  tasks.foldl (fun s x => advance cap x.1 x.2 s) (Script.mk roots [])

def solve (cap b : Nat) (ts : List Token) (roots : Set) := sweep cap (tag b ts) roots

variable {p : Limits} {h out : Bytes} {b cap i : Nat} {t : Token} {ts : List Token}
  {g f : Nat → Prop} {roots : Set}

theorem nil (cap b : Nat) (roots : Set) : solve cap b [] roots = ⟨roots,[]⟩ := rfl

theorem cons (cap b : Nat) (t : Token) (ts : List Token) (roots : Set) :
    solve cap b (t::ts) roots = advance cap b t (solve cap (b+t.size) ts roots) := by
  rw [solve,sweep,tag,List.foldl_append];rfl

theorem Closed.extend (ok : Closed cap f b ts) (up : ∀ i, f i → g i)
    (fixed : ∀ i, b < i → g i → f i) : Closed cap g b ts := by
  induction ts generalizing b with
  | nil => trivial
  | cons t ts ih =>
    rw [Closed] at ok ⊢
    refine ⟨fun i a h mem j src => up _ (ok.1 i a h (fixed _ a mem) j src),
      ih ok.2 (fun i a => fixed i (by omega))⟩

structure Least (cap b : Nat) (ts : List Token) (roots : Set) (s : Script) : Prop where
  shape : Shape s b
  covers : ∀ i ∈ roots, s.has i
  closure : Closed cap s.has b ts
  minimal : ∀ g, (∀ i ∈ roots, g i) → Closed cap g b ts → ∀ i, s.has i → g i

theorem exact (run : Expands p h ts out) (cap : Nat)
    (fits : ∀ i ∈ roots, i ≤ h.length+out.length) :
    Least cap h.length ts roots (solve cap h.length ts roots) := by
  induction run with
  | nil h =>
    rw [nil]
    exact ⟨⟨fits,by simp [Script.writes],by simp [Script.writes]⟩,
      fun _ h => .inl h,trivial,by simp only [Script.has,Script.writes,List.map_nil,List.not_mem_nil,or_false];exact fun _ e _ => e⟩
  | @cons h t ts x y step later ih =>
    rw [cons,← step.size,← List.length_append]
    have rest := ih (by simpa only [List.length_append,Nat.add_assoc] using fits)
    rw [List.length_append,step.size] at rest ⊢
    refine ⟨rest.shape.keep step cap,fun i mem => union_iff.mpr (.inl (rest.covers i mem)),?_,?_⟩
    · rw [Closed]
      refine ⟨?_,rest.closure.extend (fun _ h => union_iff.mpr (.inl h))
        (fun i gt => (after_iff step (by omega : h.length < i)).mp)⟩
      intro i gt small hit j src
      have mem := (after_iff step gt).mp hit
      have got := mem.resolve_right (fun eq => Nat.not_lt_of_ge small (rest.shape.hi i eq))
      exact union_iff.mpr (.inr ⟨i,got,gt,src⟩)
    · intro g seeds closed i hit
      rw [Closed] at closed
      have paid := rest.minimal g seeds closed.2
      rcases union_iff.mp hit with old|⟨j,mem,gt,src⟩
      · exact paid i old
      · exact closed.1 j gt (rest.shape.lo j mem) (paid j (.inl mem)) i src

end RCompress.LZ.Demand
