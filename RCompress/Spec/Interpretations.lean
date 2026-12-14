import RCompress.Formats.Brotli.Instruction
import RCompress.Formats.Deflate.Dynamic
import RCompress.Formats.Zstd.Decoder

/-! Reading choices corresponding to reported or deferred changes
    in the RFC Editor snapshot. No extra production is silently added. -/
namespace RCompress.Review
open Wire

/-- RFC 1951 §§3.1.1 and 3.2.5. List order here is consumption order. -/
theorem extra14 (tail : Bits) :
    readLow 4 ([false,true,true,true]++tail) = some (14,tail) ∧
    readLow 4 ([true,true,true,false]++tail) = some (7,tail) :=
  ⟨readLow_emit (by decide : 14 < 2^4) _,readLow_emit (by decide : 7 < 2^4) _⟩

/-- An absent distance alphabet provides no zero-bit distance. -/
theorem no_symbol {b : Deflate.Dynamic.Books} {n : Nat}
    (empty : b.distances = List.replicate n 0) (bs : Bits) :
    b.dd.parse bs = none := by
  cases read : b.dd.parse bs with
  | none => rfl
  | some out =>
    obtain ⟨s,r⟩ := out
    have hit : 0 < PrefixCode.width b.distances s := (b.dd.parse_iff.mp read).1
    rw [empty,PrefixCode.width,List.getElem?_replicate] at hit
    split at hit <;> contradiction

open Brotli in
/-- An implicit distance cannot consume a block-type change,
    even when the explicit distance counter stands at zero. -/
theorem implicit_category {t : ContextTables} {c : Coding} {d next : Category}
    {q : Command} {x : Inserted} {recent : Recent} {ref : Reference} {bs tail : Bits}
    (flag : q.implicitDistance = true)
    (got : (reference t c d recent q x).run bs = some ((ref,next),tail)) : next = d := by
  simp only [reference,flag,↓reduceIte,Grammar.run_bind,Grammar.run_pure,Option.bind_some] at got
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  rfl

open Zstd

theorem retain_tree {old new : Option Huffman.Book} {h : Literals.Header} {pool bytes : Bytes}
    (data : Literals.Data old h pool new bytes) (notFresh : h.kind ≠ 2) :
    new = old := by cases data <;> first | rfl | contradiction

theorem sequence_reserved {ll ofc ml : Nat} {xs : Bytes} (ok : Seq.Modes ll ofc ml xs) :
    value (unpack xs) % 4 = 0 := by
  rw [ok.2.2.2.2]
  omega

theorem registration {p : Policy} {id : Nat} (publicUse : p.publicUse = true)
    (nonzero : 0 < id) (reserved : id ≤ 32767 ∨ 2^31 ≤ id) :
    permittedId p id = p.registered id := by
  unfold permittedId
  rcases reserved with low|high
  · simp [publicUse,Nat.ne_of_gt nonzero,Nat.not_lt.mpr low]
  · simp [publicUse,Nat.ne_of_gt nonzero,Nat.not_lt.mpr high]

theorem private_use {p : Policy} (localUse : p.publicUse = false) (id : Nat) :
    permittedId p id = true := by simp [permittedId,localUse]

theorem positive_repeats (r : WindowRule) (total content : Nat) :
    ¬ repeatOK r total content 0 := by simp [repeatOK]

end RCompress.Review
