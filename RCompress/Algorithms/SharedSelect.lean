import RCompress.Algorithms.SharedDecision
import RCompress.Core.LateChoice

namespace RCompress.Deflate.Cache
open LZ

def scheduled (options : List Training.Source) (v : Bind.View) (pre : Bytes) (tail : List Token) :=
  let s := capture tail
  let first := initial s v
  let picks := options.map (build s pre)
  (first::picks).minOn price (by simp)

def select (options : List Training.Source) (v : Bind.View) :=
  match Refresh.stage v.history v.tokens with
  | none => Detach.chooseRaw v
  | some (pre,tail) => write tail (scheduled options v pre tail)

variable {dict : Option Bytes} {k : Nat} {bs x : Bytes} {v : Bind.View}

theorem same (ok : Bind.Source dict k bs v x) (options : List Training.Source) :
    select options v = Refresh.pick options v := by
  let i := Credit.stop limits v.tokens
  let ts := v.tokens.drop i
  let pre := x.take (Credit.amount i v.tokens)
  let p := initial (capture ts) v
  let qs := options.map (build (capture ts) pre)
  have stage : Refresh.stage v.history v.tokens = some (pre,ts) := Refresh.portion ok.widen
  have one : Paid ts p ∧ write ts p = Detach.chooseRaw v := existing ok
  have every (parser : Training.Source) := alternate ok stage parser
  have cost (c : Choice) (mem : c ∈ p::qs) : price c = (write ts c).length := by
    rcases List.mem_cons.mp mem with eq|member
    · rw [eq];exact one.1
    · obtain ⟨o,_,rfl⟩ := List.mem_map.mp member
      exact (every o).1
  have eq : qs.map (write ts) = Refresh.variants options v := by
    rw [Refresh.variants,stage]
    simp only [Option.toList_some,List.flatMap_singleton,qs,List.map_map,Function.comp_def]
    exact List.map_congr_left fun parser _ => (every parser).2
  have identical := Late.distribute price (write ts) List.length p qs cost
  simp only [one.2,eq] at identical
  rw [select,stage]
  exact identical

def gzip (options : List Training.Source) (dict : Option Bytes) (refill k : Nat) (bs : Bytes) :=
  (Bind.read dict refill k bs).map fun v => Repack.gFrame v.info (select options v)

theorem preserves (options : List Training.Source) (dict : Option Bytes)
    (refill k : Nat) (bs : Bytes) :
    gzip options dict refill k bs = Refresh.gzip options dict refill k bs := by
  rw [gzip,Refresh.gzip]
  cases h : Bind.read dict refill k bs with
  | none => rfl
  | some s =>
    obtain ⟨_,valid⟩ := Bind.read_iff.mp h
    rw [Option.map_some,Option.map_some,same valid]

end RCompress.Deflate.Cache
