import RCompress.Formats.Container.FooterCarry

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

def relaxed : Profile := ⟨.main,true⟩
def strict : Profile := ⟨.main,false⟩

/-- Given the state that ignores trailing padding, reconstruct the
    physically-last test with only the kind of the most recent chunk. -/
def harden (pad : Bool) : AtEnd → AtEnd
  | .final f => if pad then .invalid else .final f
  | e => e

theorem combinedStep (a : Located) (pad : Bool) (t : AtEnd) :
    harden a.isPad (AtEnd.step relaxed t a) = AtEnd.step strict (harden pad t) a := by
  cases t with
  | invalid => rfl
  | final f => cases h : a.isPad <;> cases pad <;>
      simp [harden,AtEnd.step,relaxed,strict,h]
  | absent =>
    cases key : a.footer with
    | none => simp [AtEnd.step,harden,key]
    | some v =>
      obtain ⟨i,f⟩ := v
      simp [AtEnd.step,harden,key,(AtEnd.position key).2]

def physical (s : Tail) (pad : Bool) : Tail := {s with foot := harden pad s.foot}

theorem merge (s : Tail) (pad : Bool) (a : Located) :
    physical (Tail.step relaxed s a) a.isPad = Tail.step strict (physical s pad) a := by
  simp only [physical,Tail.step,combinedStep a pad]

theorem permits (s : Tail) (pad : Bool) (size ptr : Nat) :
    (physical s pad).foot.permits size ptr = (!pad && s.foot.permits size ptr) := by
  cases t : s.foot <;> cases pad <;> simp [physical,harden,t,AtEnd.permits]

end RCompress.Container.Profiles
