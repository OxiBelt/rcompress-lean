import RCompress.Formats.Zstd.Reverse.TenBytes

namespace RCompress.Zstd.Backward.Floor.Ten
open LZ Wave Wave.Joint RCompress.Zstd.Joined

variable {w : Nat} {p : Price}

theorem raw (wide : 0 < w) : Stored.Wire.FramePrice (request w) (19,plain w) := by
  have ⟨ok,eq,_⟩ := Direct.Immediate.optimal wide source
  exact ⟨(13,plain w),.inl ⟨_,select_plain true source,select_valid _ room,known.2.2.2.2,_,ok,eq⟩,rfl⟩

theorem best (wide : 0 < w) : Search.Wire.FramePrice (request w) (18,issues w) :=
  ⟨(12,issues w),.inr ⟨_,compressed wide,show 9 ≤ 131072 by decide,rfl⟩,rfl⟩

theorem plain_low {b : Block} (ok : Plain b source)
    (byte : b.bytes.length = p.1) {us : List Wave.Task}
    (sched : Schedule [Direct.mode w] (Direct.Immediate.ops source) us) (eq : us.length = p.2) :
    Under (13,plain w) p := by
  exact ⟨Nat.le_trans (Nat.le_of_eq known.2.2.2.2.symm)
    (Nat.le_trans (select_min ok true) (Nat.le_of_eq byte)),
    Nat.le_trans (Direct.lower sched) (Nat.le_of_eq eq)⟩

theorem earlier (ok : Stored.Wire.FramePrice (request w) p) :
    Under (19,plain w) p := by
  obtain ⟨q,(plainH|⟨u,legal,_,rfl⟩),rfl⟩ := ok
  · obtain ⟨_,h,_,len,_,sched,n⟩ := plainH
    have le := plain_low (p := q) h len sched n
    exact ⟨Nat.add_le_add_left le.1 6,le.2⟩
  · have min := Stored.Wire.plain_low legal
    obtain ⟨ts,ok,len,_⟩ := legal
    have low := base ok
    rw [len] at low
    exact ⟨Nat.add_le_add_left (Nat.add_le_add_left low 3) 6,min⟩

theorem later (wide : 0 < w) (ok : Search.Wire.FramePrice (request w) p) :
    18 ≤ p.1 ∧ plain w ≤ p.2 ∧ (p.1 = 18 → issues w ≤ p.2) := by
  obtain ⟨q,(plainH|⟨u,legal,_,rfl⟩),rfl⟩ := ok
  · obtain ⟨_,h,_,len,_,sched,n⟩ := plainH
    have ⟨byte,time⟩ := plain_low (p := q) h len sched n
    simp only at byte ⊢
    exact ⟨by omega,time,by omega⟩
  · have ⟨byte,time,min⟩ := lower wide legal
    exact ⟨Nat.add_le_add_left (Nat.add_le_add_left byte 3) 6,time,fun h => min (by omega)⟩

theorem before (s : Stored.Provider) (wide : 0 < w) :
    p ∈ (Stored.Wire.options s (request w)).map (Stored.Wire.framed (request w)) ↔
      p = (19,plain w) := by
  rw [Stored.Wire.frame_frontier wide room ⟨Nat.le_refl _,Nat.le_refl _⟩]
  constructor
  · rintro ⟨ok,min⟩
    exact (min _ (raw wide) (earlier ok)).symm
  · rintro rfl
    exact ⟨raw wide,fun _ ok low => low.eq (earlier ok)⟩

theorem after (s : Search.Solver) (wide : 0 < w) :
    p ∈ (Search.Wire.options s (Search.Wire.fresh (request w))).map (Search.Wire.framed (request w)) ↔
      p = (18,issues w) ∨ (p = (19,plain w) ∧ plain w < issues w) := by
  rw [Search.Wire.frame_frontier wide room ⟨Nat.le_refl _,Nat.le_refl _⟩]
  have rawOK : Search.Wire.FramePrice (request w) (19,plain w) := by
    obtain ⟨q,h,eq⟩ := raw wide
    exact ⟨q,Search.Compare.subset h,eq⟩
  constructor
  · rintro ⟨ok,min⟩
    have ⟨a,b,c⟩ := later wide ok
    by_cases eq : p.1 = 18
    · exact .inl (min _ (best wide) ⟨a,c eq⟩).symm
    have same := min _ rawOK ⟨show 19 ≤ p.1 by omega,b⟩
    refine .inr ⟨same.symm,?_⟩
    apply Nat.lt_of_not_ge
    intro le
    have bad := (min _ (best wide) ⟨a,Nat.le_trans le b⟩).trans same.symm
    exact (by decide : (18 : Nat) ≠ 19) (congrArg Prod.fst bad)
  · rintro (rfl|⟨rfl,strict⟩)
    · refine ⟨best wide,?_⟩
      intro q ok low
      have ⟨a,_,c⟩ := later wide ok
      exact low.eq ⟨a,c (Nat.le_antisymm low.1 a)⟩
    · refine ⟨rawOK,?_⟩
      intro q ok low
      have ⟨a,b,c⟩ := later wide ok
      have d : q.2 ≤ plain w := low.2
      exact low.eq ⟨show 19 ≤ q.1 by omega,b⟩

theorem contrast : issues 3 = 4 ∧ plain 3 = 4 ∧ issues 4 = 4 ∧ plain 4 = 3 := by decide +kernel

def changeBy (s : Search.Solver) (first : Stored.Provider) (w n : Nat) :=
  ∃ a : Joined.Request, a.source.length ≤ n ∧ a.width = w ∧ a.work.Full ∧
    ∃ q, q ∈ (Search.Wire.options s (Search.Wire.fresh a)).map (Search.Wire.framed a) ∧
      q ∉ (Stored.Wire.options first a).map (Stored.Wire.framed a)

theorem threshold (s : Search.Solver) (first : Stored.Provider) (wide : 0 < w) (n : Nat) :
    changeBy s first w n ↔ 10 ≤ n := by
  constructor
  · rintro ⟨a,small,eq,all,q,hit,no⟩
    subst w
    exact Nat.le_of_not_gt fun short => no ((parity s first wide (by omega) all).mp hit)
  · intro le
    refine ⟨request w,le,rfl,⟨Nat.le_refl _,Nat.le_refl _⟩,(18,issues w),
      (after s wide).mpr (.inl rfl),?_⟩
    intro old
    have eq := (before first wide).mp old
    exact (by decide : (18 : Nat) ≠ 19) (congrArg Prod.fst eq)

end RCompress.Zstd.Backward.Floor.Ten
