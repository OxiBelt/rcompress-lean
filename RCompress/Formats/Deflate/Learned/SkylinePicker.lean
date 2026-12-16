import RCompress.Formats.Deflate.Learned.SkylineGraph

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint

variable {b : Model} {r : Request} {i n d : Nat} {m : Method} {t : Token}

theorem valid (wide : 0 < r.width) (hit : t ∈ edges b r m i) :
    r.work.restricted.Allowed i t ∧ fits r.work.cap t ∧ b.enabled t := by
  rcases List.mem_append.mp hit with literal|copy
  · obtain ⟨mem,yes⟩ := List.mem_filter.mp literal
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp mem
    exact ⟨Spans.lit.mp (List.mem_map.mpr ⟨_,seen,rfl⟩),rfl,yes⟩
  obtain ⟨j,lo,_,ok,e,chosen,rfl⟩ := included.mp copy
  obtain ⟨live,yes⟩ := (Skyline.total b.books wide _).valid e chosen
  obtain ⟨s,mem,hi,rfl⟩ := (JointFixed.Sweep.ready ..).mp live
  have claim := JointFixed.Sweep.admitted mem
  have good := Spans.matches_iff.mpr
    (show ∃ u ∈ JointFixed.Sweep.spans r i, u.distance = s.distance ∧ u.lo ≤ j ∧ j ≤ u.hi from
      ⟨s,mem,rfl,by rw [claim.2.2.2.1];exact lo,hi⟩)
  exact ⟨good.1,good.2,decide_eq_true ⟨of_decide_eq_true ok,yes.2.2⟩⟩

theorem cover (wide : 0 < r.width) (sat : 2*r.width-2 ≤ r.work.cap)
    (legal : r.work.restricted.Allowed i t) (fit : fits r.work.cap t) (on : b.enabled t) :
    ∃ u ∈ edges b r m i, Replaces (guardTariff b r) r.width r.work.cap u t := by
  cases t with
  | lit c => exact ⟨_,List.mem_append_left _ (List.mem_filter.mpr ⟨Spans.lit.mpr legal,on⟩),.refl ..⟩
  | copy d n =>
    obtain ⟨s,mem,eq,lo,hi⟩ := Spans.matches_iff.mp ⟨legal,fit⟩
    have small := JointFixed.Sweep.endpoint (r := r) mem
    have size : 3 ≤ n := Nat.le_trans (Nat.le_of_eq (JointFixed.Sweep.admitted
      (r := r) mem).2.2.2.1.symm) lo
    have live : d ∈ JointFixed.Sweep.live r i n :=
      (JointFixed.Sweep.ready ..).mpr ⟨s,mem,hi,eq⟩
    have ⟨pos,limited⟩ := JointFixed.Sweep.legal r i n d live
    rw [Model.enabled,decide_eq_true_eq] at on
    have enabled : Live b.books d := ⟨pos,limited,on.2⟩
    have front := Skyline.total b.books wide (JointFixed.Sweep.live r i n)
    obtain ⟨e,seen,better⟩ := front.covers d ⟨live,enabled⟩
    have hit : Token.copy e n ∈ edges b r m i := List.mem_append_right _
      (included.mpr ⟨n,size,Nat.le_trans hi small,decide_eq_true on.1,e,seen,rfl⟩)
    exact ⟨_,hit,(guarded r wide (by omega : 0 < n) sat
      (front.valid _ seen).2 enabled on.1).mpr better⟩

def picker (b : Model) (r : Request) (m : Method)
    (wide : 0 < r.width) (sat : 2*r.width-2 ≤ r.work.cap) :
    Gate.Picker (b.tariff r) b.enabled r.work.restricted r.width r.work.cap where
  edges := edges b r m
  valid _ _ := valid wide
  covers _ _ := cover wide sat

end RCompress.Deflate.Learned.Skyline.Schedule
