import RCompress.Formats.Zstd.Joint.PrepaidMachine

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open LZ LZ.Wave Joint

def selector (r : Request) :
    Joint.Selector (repriced r).tariff r.work.restricted r.width r.work.cap where
  edges := (Compact.selector r).edges
  allowed := (Compact.selector r).allowed
  covers i t edge fit := by
    obtain ⟨x,hit,ok⟩ := (Compact.selector r).covers i t edge fit
    exact ⟨x,hit,ok.size,ok.code,ok.schedule⟩

variable {r : Request} {domain : Domain} {x : Solution Position Unit}

theorem full_cost {ts : List Token} (ok : Expands Group.limits [] ts r.source) :
    (repriced r).cost ts = (program r).cost ts := final_price _ ok

theorem witness_ok (legal : Sound domain Group.limits [] r.source)
    (live : Real (repriced r).tariff domain r.width r.work.cap x) :
    Real (program r).tariff domain r.width r.work.cap x := by
  obtain ⟨valid,enc,close,run⟩ := live
  have price : (repriced r).cost x.tokens = x.price.1 :=
    (repriced r).charges.mp ⟨x.code,enc,close⟩
  rw [full_cost (legal _ valid)] at price
  have code := (repriced r).unique.mp enc
  rw [repriced,unchanged] at code
  refine ⟨valid,(program r).unique.mpr code,?_,run⟩
  rw [code]
  exact congrArg some price

theorem restore_answer (legal : Sound domain Group.limits [] r.source)
    {xs : List (Solution Position Unit)}
    (good : Answer (repriced r).tariff domain r.width r.work.cap xs) :
    Answer (program r).tariff domain r.width r.work.cap xs := by
  refine ⟨fun _ hit => witness_ok legal (good.valid _ hit),?_,good.distinct⟩
  rintro p ⟨ts,live,price,plans⟩
  have cost := (program r).charges.mp price
  rw [← full_cost (r := r) (legal ts live)] at cost
  exact good.covers p ⟨_,live,(repriced r).charges.mpr cost,plans⟩

def simple (r : Request) := r.work.usingSelector (repriced r).tariff (selector r)

theorem original (wide : 0 < r.width) :
    Answer (program r).tariff r.work.routes r.width r.work.cap (simple r) :=
  restore_answer r.work.sound (r.work.selected _ _ wide)

theorem prices (wide : 0 < r.width) (p : Price) :
    p ∈ (simple r).map Solution.price ↔ p ∈ (filtered r).map Solution.price :=
  (original wide).exact.trans (Compact.selected wide).exact.symm

end RCompress.Zstd.Joined.Stored.Compact.Context
