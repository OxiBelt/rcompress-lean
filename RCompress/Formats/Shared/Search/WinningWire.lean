import RCompress.Formats.Shared.Search.CheapestMatch

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

open Brotli.Singleton

structure Index where
  prefixSize : Nat
  books : Books

def prepareIndex (rule : Policy) (s : Standard) (f : Shared.File) : Index :=
  ⟨f.lz.length,prepareBooks rule s f⟩

def Index.write (ix : Index) (out : Bytes) : Option Bytes := do
  if out = [] then none else
    let a ← winner ix.prefixSize ix.books out
    return (Singleton.choose (ix.prefixSize+1+a.id)).write a.base out.length

def Language (s : Standard) (large : Bool) (f : Shared.File) (out wire : Bytes) :=
  ∃ n i, Spelling s large f n i out wire

def Shortest (s : Standard) (large : Bool) (f : Shared.File) (out wire : Bytes) :=
  Language s large f out wire ∧ ∀ v, Language s large f out v → wire.length ≤ v.length

variable {s : Standard} {f : Shared.File} {large : Bool} {out wire raw : Bytes}
  {rule : Policy}

theorem written :
    (prepareIndex rule s f).write out = some wire ↔
      0 < out.length ∧ ∃ a, winner f.lz.length (prepareBooks rule s f) out = some a ∧
        wire = Singleton.encode f a.base a.id out.length := by
  simp only [Index.write,prepareIndex,Singleton.encode,address]
  by_cases zero : out = []
  · simp [zero]
  · simp [zero,List.length_pos_iff,Option.bind_eq_some_iff,eq_comm (a := wire)]

theorem accepts (ok : f.Valid large) (rule : Policy) (s : Standard) (out : Bytes) :
    ((prepareIndex rule s f).write out).isSome ↔ ∃ wire, Language s large f out wire := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨pos,a,win,rfl⟩ := written.mp h
    exact ⟨_,_,_,(optimalAt (chosen ok win).1 pos).1⟩
  · rintro ⟨_,n,i,hit,pos,_⟩
    obtain ⟨a,win⟩ := Option.isSome_iff_exists.mp
      ((success ok rule s out).mpr ⟨n,i,hit⟩)
    exact ⟨_,written.mpr ⟨pos,a,win,rfl⟩⟩

theorem smallest (ok : f.Valid large)
    (got : (prepareIndex rule s f).write out = some wire) :
    Shortest s large f out wire ∧ wire.length ≤ 19 := by
  obtain ⟨pos,a,win,rfl⟩ := written.mp got
  have actual := (chosen ok win).1
  have limit := safe actual
  refine ⟨⟨⟨_,_,(optimalAt actual pos).1⟩,?_⟩,?_⟩
  · rintro _ ⟨n,i,hit,_,c,good,rfl⟩
    have low := bitMinimum ok win hit good
    rw [lengthsExact actual,Choice.write,Wire.pack_length]
    unfold charge at low
    unfold bytePrice address
    omega
  · rw [lengthsExact actual]
    exact (atMost limit.1 limit.2.2.1 _).1

theorem result (valid : Shared.File.WireWord large f raw)
    (got : (prepareIndex rule s f).write out = some wire) (k : Nat) :
    Shared.decompress s large raw k wire = if out.length ≤ k then some out else none := by
  obtain ⟨pos,_,win,rfl⟩ := written.mp got
  exact exactBudget (chosen valid.1 win).1 valid pos

end Length

end RCompress.Shared.Search
