import RCompress.Formats.Shared.Search.Share.StagedEntries

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

open Length

def groupPlan (b : Bank) (n : Nat) (js : List Job) (sel : Selection) : List Reader :=
  (families js).flatMap (batch b n sel js)

def execute (qs : List Reader) (out : Bytes) :=
  let m := out.length
  reduce qs fun read => read m out

theorem regroup (b : Bank) (n : Nat) (js : List Job) (sel : Selection)
    (rule : Policy) :
    groupPlan b n js sel =
      ((families js).flatMap (members js)).map (fun j => (preparePage b n j rule).ask) := by
  rw [groupPlan,List.map_flatMap]
  congr 1
  funext f
  exact batch_eq b n sel js f rule

theorem lengthPlan (b : Bank) (n : Nat) (js : List Job) (sel : Selection) :
    (groupPlan b n js sel).length = js.length := by
  rw [regroup b n js sel fewer,List.length_map,List.length_flatMap]
  exact sizeOnce js

theorem groupSolution (b : Bank) (n : Nat) (js : List Job) (sel : Selection)
    (rule : Policy) (out : Bytes) :
    execute (groupPlan b n js sel) out =
      askAt (js.map (fun j => preparePage b n j rule)) out := by
  apply equal
  intro k
  rw [regroup b n js sel rule]
  simp only [execute,askAt,reduce_iff,List.mem_map]
  constructor
  · rintro ⟨q,⟨j,mem,rfl⟩,hit⟩
    exact ⟨_,⟨_,collect.mp mem,rfl⟩,hit⟩
  · rintro ⟨q,⟨j,mem,rfl⟩,hit⟩
    exact ⟨_,⟨_,collect.mpr mem,rfl⟩,hit⟩

end RCompress.Shared.Search.Share
