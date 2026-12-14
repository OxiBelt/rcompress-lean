import RCompress.Oracle.AliasSchedule

namespace RCompress.Deflate.Variant.Enumeration
open LZ Wire RCompress.Deflate.Dynamic

variable {ts us : List Token} {t u : Token} {b : Books} {bs : Bits}

theorem forward (ok : Events b.ll b.dd ts bs) :
    ∃ us ∈ schedules ts, Ready b.ll b.dd us ∧ (body b.ll b.dd us).length = bs.length := by
  induction ok with
  | endCode last =>
    rcases encoding.mp last with ⟨yes,rfl⟩|⟨_,eq,_⟩
    · exact ⟨[],List.mem_cons_self,⟨yes,by simp⟩,rfl⟩
    · contradiction
  | @next t ts word tail item _ ih =>
    obtain ⟨us,mem,ready,eq⟩ := ih
    rcases encoding.mp item with ⟨yes,rfl⟩|⟨d,copy,alt,rfl⟩
    · have same : t = Learn.mapToken false t := by cases t <;> simp [Learn.mapToken]
      refine ⟨t::us,step.mpr ⟨option_iff.mpr ⟨false,same⟩,mem⟩,
        ready_cons.mpr ⟨yes,ready⟩,?_⟩
      rw [body,List.length_append,List.length_append,eq]
    · cases copy
      refine ⟨.copy d 257::us,step.mpr ⟨option_iff.mpr ⟨true,rfl⟩,mem⟩,
        ready_cons.mpr ⟨(Learn.proxy ..).1.mpr alt,ready⟩,?_⟩
      rw [body,List.length_append,List.length_append,eq,(Learn.proxy ..).2]
      rfl

theorem backward (mem : us ∈ schedules ts) (ready : Ready b.ll b.dd us) :
    ∃ bs, Events b.ll b.dd ts bs ∧ bs.length = (body b.ll b.dd us).length := by
  induction ts generalizing us with
  | nil =>
    simp [schedules] at mem
    subst us
    exact ⟨_,.endCode (encoding.mpr (Or.inl ⟨ready.1,rfl⟩)),rfl⟩
  | cons t ts ih =>
    obtain ⟨u,option,pick⟩ := List.mem_flatMap.mp mem
    obtain ⟨tail,taken,rfl⟩ := List.mem_map.mp pick
    obtain ⟨flag,rfl⟩ := option_iff.mp option
    obtain ⟨one,more⟩ := ready_cons.mp ready
    obtain ⟨ys,valid,eq⟩ := ih taken more
    refine ⟨_,.next (Learn.realized one) valid,?_⟩
    rw [body,List.length_append,List.length_append,Learn.width,eq]

theorem same_prices (n : Nat) :
    (∃ bs, Events b.ll b.dd ts bs ∧ bs.length = n) ↔
      ∃ us ∈ schedules ts, Ready b.ll b.dd us ∧ (body b.ll b.dd us).length = n := by
  constructor
  · rintro ⟨_,h,rfl⟩;exact forward h
  · rintro ⟨_,mem,h,rfl⟩;exact backward mem h

end RCompress.Deflate.Variant.Enumeration
