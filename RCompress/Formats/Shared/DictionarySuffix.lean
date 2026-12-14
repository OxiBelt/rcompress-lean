import RCompress.Formats.Brotli.SuffixCertificate
import RCompress.Formats.Shared.Stream

namespace RCompress.Shared.File
open Wire Brotli Retention

def trim (file : File) (k : Nat) := {file with lz := file.lz.drop (file.lz.length-k)}

variable {large : Bool} {file : File} {k : Nat} {xs : Bytes}

theorem trim_size (small : k ≤ file.lz.length) : (file.trim k).lz.length = k := by
  simp [trim];omega

theorem trim_valid (ok : file.Valid large) (small : k ≤ file.lz.length) :
    (file.trim k).Valid large :=
  ⟨by rw [trim_size small];exact Nat.le_trans small ok.1,ok.2⟩

theorem trim_compile (file : File) (s : Standard) (k : Nat) :
    (file.trim k).compile s = restrictSources (file.compile s) k := by
  simp [trim,compile,restrictSources,suffix]

/-- A constant header and an immutable suffix of a validated source
    file. The old integer may be a redundant spelling. -/
structure Patch where
  front : Bytes
  skip : Nat
  deriving Repr, BEq

def Patch.apply (p : Patch) (xs : Bytes) := p.front ++ xs.drop p.skip

def cut (xs : Bytes) (k : Nat) : Option Patch := do
  let (count,width,_) ← Varint.field.run (xs.drop signature.length)
  if k ≤ count then
    some ⟨signature ++ Varint.put k,signature.length+width+(count-k)⟩
  else none

theorem exact_cut (wire : WireWord large file xs) (small : k ≤ file.lz.length) :
    ∃ patch, cut xs k = some patch ∧ patch.apply xs = (file.trim k).put ∧
      patch.front.length ≤ 11 ∧ patch.skip ≤ xs.length ∧
      (patch.apply xs).length + (file.lz.length-k) ≤ xs.length := by
  obtain ⟨valid,raw,spells,short,rfl⟩ := wire
  have field : Varint.field.accepts file.lz.length raw := ⟨spells,short⟩
  have pass := ByteGrammar.emit field (file.lz ++ file.tables.put)
  have fee : (Varint.put k).length ≤ raw.length := by
    have bound := spells.bounds
    exact Varint.size_iff.mpr ⟨bound.1,Nat.lt_of_le_of_lt small bound.2⟩
  let p : Patch := ⟨signature ++ Varint.put k,signature.length+raw.length+(file.lz.length-k)⟩
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · simp only [cut,writeWith,List.drop_left,pass,Option.bind_eq_bind,Option.bind_some,
      small,↓reduceIte];rfl
  · have moved : (file.writeWith raw).drop p.skip =
        file.lz.drop (file.lz.length-k) ++ file.tables.put := by
      simp only [writeWith,p,← List.drop_drop,List.drop_left]
      rw [List.drop_append_of_le_length (by omega)]
    rw [Patch.apply,moved,put,trim_size small,writeWith]
    simp [trim,p]
  · simp only [p,List.length_append,show signature.length = 2 by rfl];omega
  · simp only [p,writeWith,List.length_append];omega
  · simp only [p,writeWith,Patch.apply,List.length_append,List.length_drop];omega

end RCompress.Shared.File
