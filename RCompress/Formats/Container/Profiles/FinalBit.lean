import RCompress.Formats.Container.Profiles.PaddingWitness

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

structure Watch where
  tail : Tail
  pad : Bool
  deriving Repr,BEq,DecidableEq

def Watch.start : Watch := ⟨Tail.start,false⟩

def Watch.push (s : Watch) (a : Located) : Watch :=
  ⟨Tail.step relaxed s.tail a,a.isPad⟩

def Watch.view (s : Watch) (p : Profile) :=
  if p.paddingAfterFooter then s.tail else physical s.tail s.pad

theorem Watch.stepEq (s : Watch) (a : Located) (p : Profile) :
    (s.push a).view p = Tail.step p (s.view p) a := by
  rcases p with ⟨mode,_|_⟩
  · exact merge s.tail s.pad a
  · rfl

theorem Watch.initial (p : Profile) : Watch.start.view p = Tail.start := by
  cases p with
  | mk c pad => cases pad <;> rfl

theorem Watch.fold (s : Watch) (xs : List Located) (p : Profile) :
    (xs.foldl Watch.push s).view p = xs.foldl (Tail.step p) (s.view p) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,ih,stepEq]

def ends (before : Bool) : List Located :=
  let pad := Piece.padding 0
  let footer := Piece.footer ⟨0,0⟩
  if before then [⟨9,Chunk.make pad⟩,⟨10,Chunk.make footer⟩]
  else [⟨9,Chunk.make footer⟩,⟨13,Chunk.make pad⟩]

theorem separated :
    let a := (ends true).foldl Watch.push Watch.start
    let b := (ends false).foldl Watch.push Watch.start
    a.tail = b.tail ∧ (a.view strict).foot.permits 14 0 = true ∧
      (b.view strict).foot.permits 14 0 = false := by decide +kernel

theorem needBit :
    ¬∃ g : Tail → Bool, ∀ xs : List Located,
      g (xs.foldl Watch.push Watch.start).tail =
        ((xs.foldl Watch.push Watch.start).view strict).foot.permits 14 0 := by
  rintro ⟨g,all⟩
  have x := all (ends true)
  have y := all (ends false)
  rw [separated.1,separated.2.1] at x
  rw [separated.2.2] at y
  exact Bool.noConfusion (x.symm.trans y)

end RCompress.Container.Profiles
