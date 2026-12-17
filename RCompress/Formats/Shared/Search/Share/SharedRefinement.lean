import RCompress.Formats.Shared.Search.Share.SharedPrepared
import RCompress.Formats.Shared.Search.WinningWire

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

open Length

def atBase (strategy : Strategy) (n : Nat) (d : Dictionary) : Shelf :=
  let b := band d n
  let fs := if b.size = 0 then [] else
    let js := jobs d.transforms
    groupPlan b n js (strategy b n js)
  ⟨d.capacity n,execute fs⟩

theorem unchanged (st : Strategy) (rule : Policy) (n : Nat) (d : Dictionary) :
    atBase st n d = Length.shelf rule n d := by
  unfold atBase Length.shelf buildAt
  dsimp only
  congr 1
  funext out
  split
  · rfl
  · exact groupSolution ..

def library (st : Strategy) (s : Standard) (f : Shared.File) : Books :=
  let ds := sources s f
  bases.map fun n => (n,ds.map (atBase st n))

theorem sameBooks (st : Strategy) (rule : Policy) (s : Standard) (f : Shared.File) :
    library st s f = prepareBooks rule s f := by
  have fn : atBase st = Length.shelf rule := by
    funext n d
    exact unchanged ..
  simp only [library,prepareBooks,Length.ordered,fn]

def index (st : Strategy) (s : Standard) (f : Shared.File) : Length.Index :=
  ⟨f.lz.length,library st s f⟩

theorem sameIndex (st : Strategy) (rule : Policy) (s : Standard) (f : Shared.File) :
    index st s f = prepareIndex rule s f := by rw [index,prepareIndex,sameBooks st rule]

theorem equivalent (a b : Strategy) (s : Standard) (f : Shared.File) (out : Bytes) :
    (index a s f).write out = (index b s f).write out := by
  rw [sameIndex a fewer,sameIndex b fewer]

theorem reference {d : Dictionary} (ok : d.words.Valid) (st : Strategy)
    (n : Nat) (out : Bytes) :
    (atBase st n d).ask out = direct d n out := by
  rw [unchanged st fewer]
  exact rowReference ok fewer n out

end RCompress.Shared.Search.Share
