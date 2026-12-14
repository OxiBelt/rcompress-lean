import RCompress.Algorithms.OpenAllocate

namespace RCompress.Deflate.Allocate
open Collect

def Efficient (cap : Nat) (fs : List Entry) (used size : Nat) :=
  (∃ xs, Open cap fs xs used ∧ xs.length = size) ∧
    ∀ ys z, Open cap fs ys z → z ≤ used → ys.length ≤ size → z = used ∧ ys.length = size

def curve (ts : List Ticket) : List (Nat × Nat) :=
  let hist := Marginal.train (costs ts)
  let start := mandatory ts
  let price := baseline ts
  (List.range (hist.size+1)).map fun k => (start+k,price-hist.query k)

variable {cap used size : Nat} {fs : List Entry}

theorem frontier (c : 0 < cap) (ok : Inputs fs) :
    Efficient cap fs used size ↔
      ∃ k, k ≤ Marginal.above 0 (costs (offers cap fs)) ∧ used = mandatory (offers cap fs)+k ∧
      size+Marginal.optimum (costs (offers cap fs)) k = baseline (offers cap fs) := by
  constructor
  · rintro ⟨⟨xs,path,rfl⟩,best⟩
    have lo := path.required c ok
    obtain ⟨es,_,cert⟩ := realizes c ok (used-mandatory (offers cap fs))
    have small := cert.best xs used path (by omega)
    have chosen := best _ _ cert.valid (by rw [cert.used];omega) small
    refine ⟨used-mandatory (offers cap fs),?_,by omega,?_⟩
    · have := cert.used;omega
    · rw [← chosen.2,cert.price]
  · rintro ⟨k,range,rfl,price⟩
    obtain ⟨es,_,cert⟩ := realizes c ok k
    have eq := cert.used
    rw [Nat.min_eq_left range] at eq
    have valid := cert.valid
    rw [eq] at valid
    have length : (transmit es).length = size := (Nat.add_right_cancel (cert.price.trans price.symm))
    refine ⟨⟨_,valid,length⟩,?_⟩
    intro ys z path le less
    have min := cert.best _ _ path le
    have low := path.required c ok
    by_cases strict : z < mandatory (offers cap fs)+k
    · have under := path.lower c ok (extra := z-mandatory (offers cap fs)) (by omega)
      have inc := Marginal.strict (inputPrices ok c) (a := z-mandatory (offers cap fs))
        (b := k) (by omega) range
      omega
    · omega

theorem curve_iff (c : 0 < cap) (ok : Inputs fs) :
    (used,size) ∈ curve (offers cap fs) ↔ Efficient cap fs used size := by
  have data := inputPrices ok c
  have len : (Marginal.train (costs (offers cap fs))).size =
      Marginal.above 0 (costs (offers cap fs)) := by
    rw [Marginal.train_eq data]
    exact (Marginal.census data).2.2.2.2.2.2.symm
  rw [frontier c ok,curve]
  simp only [List.mem_map,List.mem_range,Prod.mk.injEq,len,Marginal.query_eq data]
  constructor
  · rintro ⟨k,low,e,d⟩
    obtain ⟨_,_,cert⟩ := realizes c ok k
    have := cert.price
    exact ⟨k,by omega,e.symm,by omega⟩
  · rintro ⟨k,low,e,d⟩
    exact ⟨k,by omega,e.symm,by omega⟩

theorem efficientResult {es : List Segment} {limit : Nat} (ok : Inputs fs)
    (hit : plan cap limit fs = some es) :
    Efficient cap fs (edits es) (transmit es).length := by
  obtain ⟨c,_,_,out⟩ := selected ok hit
  apply (frontier c ok).mpr
  exact ⟨_,Nat.min_le_right ..,out.used,by rw [Marginal.upperCap (inputPrices ok c),out.price]⟩

end RCompress.Deflate.Allocate
