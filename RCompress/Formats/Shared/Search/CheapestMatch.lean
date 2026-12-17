import RCompress.Formats.Shared.Search.CompiledQuery

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

open Brotli.Singleton

def charge (pre : Nat) (a : OptionID) := bits a.base (pre+1+a.id)

def winner (pre : Nat) (books : Books) (out : Bytes) :=
  (options books out).minOn? (charge pre)

variable {s : Standard} {f : Shared.File} {large : Bool} {n i : Nat} {out : Bytes}
  {rule : Policy} {a : OptionID}

theorem success (ok : f.Valid large) (rule : Policy) (s : Standard) (out : Bytes) :
    (winner f.lz.length (prepareBooks rule s f) out).isSome ↔
      ∃ n i, SourceHit s large f n i out := by
  constructor
  · rw [Option.isSome_iff_exists]
    rintro ⟨a,h⟩
    exact ⟨_,_,(canonical ok (List.minOn?_mem h)).1⟩
  · rintro ⟨_,_,hit⟩
    obtain ⟨_,_,mem⟩ := earlier rule hit
    exact List.isSome_minOn?_of_mem mem

theorem chosen (ok : f.Valid large)
    (win : winner f.lz.length (prepareBooks rule s f) out = some a) :
    SourceHit s large f a.base a.id out ∧
      ∀ n i, SourceHit s large f n i out →
        charge f.lz.length a ≤ bits n (address f i) := by
  have actual := canonical ok (List.minOn?_mem win)
  refine ⟨actual.1,?_⟩
  intro n i hit
  obtain ⟨j,le,mem⟩ := earlier rule hit
  have first := (canonical ok mem).1
  have cost := List.apply_get_minOn?_le_of_mem (f := charge f.lz.length) mem
  unfold winner at win
  rw [Option.get_of_eq_some _ win] at cost
  have low : 0 < address f j := (safe first).1
  have high := (safe hit).2.2.1
  exact Nat.le_trans cost (language n low (show address f j ≤ address f i by
    unfold address;omega) high).1

theorem bitMinimum (ok : f.Valid large)
    (win : winner f.lz.length (prepareBooks rule s f) out = some a)
    (hit : SourceHit s large f n i out)
    {c : Choice} (legal : c.Valid (address f i)) :
    charge f.lz.length a ≤ (c.raw n out.length).length := by
  have low := (chosen ok win).2 _ _ hit
  have small := safe hit
  have best := shortest small.2.2.1 legal
  rw [raw c hit.low hit.high small.2.2.2]
  unfold bits at low
  omega

theorem wrongObjectives :
    bytePrice 4 3 < bytePrice 31 1 ∧ bytePrice 12 1 < bytePrice 4 401 := by
  decide +kernel

end Length

end RCompress.Shared.Search
