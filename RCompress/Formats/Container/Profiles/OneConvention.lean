import RCompress.Formats.Container.Profiles.FlagInvolution

namespace RCompress.Container.Profiles

theorem dataNoFooter (a : Located) (only : a.dataOnly) : a.footer = none := by
  unfold Located.dataOnly at only
  unfold Located.footer
  cases z : a.chunk.value with
  | padding | content | directory => rfl
  | footer => simp [z] at only

variable {p q : Profile} {cs : List Located} {size n m : Nat}
  {f g : Frame} {xs : Bytes} {b : UInt8}

theorem disjoint (short : Closing p cs size false n) (full : Closing q cs size true m) : False := by
  cases short with
  | compact only =>
    cases full with
    | extended _ _ footer _ _ =>
      have : cs.filterMap Located.footer = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a mem
        obtain ⟨x,hit,value⟩ := List.mem_filterMap.mp mem
        rw [dataNoFooter x (only x hit)] at value
        contradiction
      rw [this] at footer
      contradiction

theorem sameBit (l : Layout p b cs size) (r : Layout q b cs size) :
    p.convention.footer b = q.convention.footer b := by
  have a := l.2
  have d := r.2
  cases left : p.convention.footer b <;> cases right : q.convention.footer b <;> try rfl
  · rw [left] at a
    rw [right] at d
    exact False.elim (disjoint a d)
  · rw [left] at a
    rw [right] at d
    exact False.elim (disjoint d a)

theorem conventionUnique (one : Structure p f xs) (two : Structure q g xs) :
    p.convention = q.convention := by
  have eq := Option.some.inj ((Frame.parse_iff.mpr one.1).symm.trans (Frame.parse_iff.mpr two.1))
  subst g
  have same := sameBit one.2 two.2
  cases a : p.convention <;> cases d : q.convention <;>
    simp [a,d,Convention.footer] at same ⊢

end RCompress.Container.Profiles
