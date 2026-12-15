import RCompress.Experiments.ReparseScript

namespace RCompress.Deflate.Surplus
open LZ Wire

variable {k : Nat} {out h : Bytes}

theorem rescued (pos : 0 < k) (path : Expands limits [] (symbols k false) out) :
    let b := books true
    let ts := Last.patch (symbols k false) out
    Expands limits [] ts out ∧ BodySpec b.ll b.dd ts (body b.ll b.dd ts) ∧
      (body b.ll b.dd ts).length ≤ bodyBits k true + 14 := by
  have all := all_low path (by simp) (alphabet k)
  have extra := endpoints (symbols k false) out all
  have ok : Ready (books true).ll (books true).dd
      (Variant.Learn.sample true (symbols k false)) := by rw [proxy];exact active pos true
  have ready := (Last.usable ok out).mpr (fun _ m => (low_cost (extra _ m)).1)
  refine ⟨Last.same path,body_encoding.mpr ⟨ready,rfl⟩,?_⟩
  have len := (Last.count (symbols k false) out).1.trans (one k)
  obtain ⟨x,one⟩ := List.length_eq_one_iff.mp len
  rw [one] at extra
  have charge := (low_cost (extra x List.mem_cons_self)).2
  rw [Last.bill,Variant.Learn.measure,proxy,attained,one]
  exact Nat.add_le_add_left (by simpa [Last.charge,PrefixCode.bill] using charge) _

theorem removes_growth (pos : 0 < k) (path : Expands limits [] (symbols k false) out) {head : Bits}
    (header : Dynamic.HeaderSpec .complete (books true) head) :
    let b := books true
    let ts := symbols k false
    let edited := Last.patch ts out
    let strict := pack (Variant.Dual.close head (body b.ll b.dd edited))
    let other := pack (Variant.Dual.close head (Variant.Learn.wire b true ts))
    Stream .complete 32768 [] out strict ∧ Variant.File .complete 32768 [] out other ∧
    strict.length ≤ other.length + 2 := by
  obtain ⟨run,events,price⟩ := rescued pos path
  have yes : Ready (books true).ll (books true).dd
      (Variant.Learn.sample true (symbols k false)) := by rw [proxy];exact active pos true
  refine ⟨StreamBits.pack (.last (.dynamic header ⟨_,events,run⟩)),
    Variant.Dual.single (.coded header (Variant.Learn.sound yes)) path,?_⟩
  simp only [pack_length,Variant.Dual.close,List.length_cons,List.length_append,
    Variant.Learn.measure,proxy,attained]
  omega

end RCompress.Deflate.Surplus
