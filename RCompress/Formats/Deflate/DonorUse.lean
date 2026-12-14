import RCompress.Formats.Deflate.RevisedTree
import RCompress.Formats.Deflate.Events
import RCompress.Formats.Deflate.AliasReady

namespace RCompress.Deflate.Variant.Donor
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

def permits (ts : List Token) (x : Choice) :=
  x.split = true ∨ x.symbol ∉ Training.left ts

instance (ts : List Token) (x : Choice) : Decidable (permits ts x) := by
  unfold permits;infer_instance

variable {b : Books} {x : Choice} {s : Nat} {t : Token} {ts : List Token} {bs : Bits}

theorem below (base : Base b) (pos : 0 < width b.literals s) : s < 285 := by
  have cap := base.1.2.1
  have bound := width_pos pos
  have miss : width b.literals 285 = 0 := base.2.2.1
  have ne : s ≠ 285 := by rintro rfl;omega
  omega

theorem retained (base : Base b) (ok : Can b x) (pos : 0 < width b.literals s)
    (kept : x.split = true ∨ s ≠ x.symbol) :
    0 < width (revise base ok).literals s := by
  rw [widths base ok (below base pos)]
  split
  next eq =>
    rw [remaining,ite_eq_left (kept.resolve_right (fun no => no eq)),allotted]
    have := ok.2.1
    omega
  next => exact pos

theorem reuse (base : Base b) (ok : Can b x) (yes : Event b.ll b.dd (some t) bs)
    (keep : x.split = true ∨ Training.symbol t ≠ x.symbol) :
    permitted (revise base ok).ll (revise base ok).dd (some t) := by
  rcases encoding.mp yes with ⟨h,rfl⟩|⟨d,eq,extra,rfl⟩
  · cases t with
    | lit a => exact retained base ok (s := a.toNat) h keep
    | copy d n =>
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
        retained base ok (s := lengthSymbol n) h.2.2.2.2.1 keep,h.2.2.2.2.2⟩
  · cases eq
    refine (strict_iff ..).mpr ⟨((extra_iff ..).mp extra).1,?_⟩
    rw [target,allotted]
    have := ok.2.1
    omega

theorem next (t : Token) (ts : List Token) :
    Training.left (t::ts) = Training.symbol t :: Training.left ts := by simp [Training.left]

theorem available (base : Base b) (ok : Can b x) (input : Events b.ll b.dd ts bs) :
    Ready (revise base ok).ll (revise base ok).dd ts ↔ permits ts x := by
  constructor
  · intro ready
    by_cases split : x.split = true
    · exact Or.inl split
    · right;intro used
      have pos := (Training.active _ ready).1 _ used
      rw [widths base ok ok.1,ite_eq_left rfl,remaining,ite_eq_right split] at pos
      contradiction
  · intro accept
    induction input with
    | endCode =>
      exact ⟨(valid base ok).2.1,by simp⟩
    | next item _ ih =>
      rw [permits,next,List.mem_cons] at accept
      exact ready_cons.mpr ⟨reuse base ok item (by grind),ih (by unfold permits;grind)⟩

end RCompress.Deflate.Variant.Donor
