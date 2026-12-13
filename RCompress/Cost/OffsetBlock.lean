import RCompress.Cost.OffsetSpan

namespace RCompress.Zstd.Seq
open Wire

variable {n s : Nat} {bs : Bytes} {ts : Tables} {before after : Option Tables} {qs : List Sequence}
  {c : Context} {h out : Bytes} {start finish : Tracks} {b : Block}

theorem amountLength (ok : Amount n bs) : 1 ≤ bs.length := by
  cases ok with
  | small _ h => exact Nat.le_of_eq h.1.symm
  | medium _ _ _ a b | large a b => rw [List.length_append,a.1,b.1];decide

theorem payloadLength (ok : Payload ts n qs bs) : 1 ≤ bs.length := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
  rw [Reverse.finish_size];omega

theorem literalLength {p q : Option Huffman.Book} {xs : Bytes}
    (ok : Literals.Section p xs q bs) : 1 ≤ bs.length := by
  cases ok with
  | block header _ _ =>
    have enough := header.bound.2.1
    rw [unpack_length] at enough
    rw [List.length_append];omega

theorem tablesSpan (cap : span ≤ s) (prior : FitsOffset s before)
    (ok : TablesSpec before ts bs) (fits : bs.length + 3 ≤ 131072) :
    Inside s ts.off := by
  cases ok with
  | @tables l o m flags a b c x y z modes _ off _ =>
    have first := modes.2.2.2.1
    rw [List.length_append,List.length_append,List.length_append] at fits
    apply offsetTable off (by omega) cap
    intro v same
    obtain ⟨_,yes,rfl⟩ := Option.map_eq_some_iff.mp same
    exact prior _ yes

theorem sectionSpan (cap : span ≤ s) (prior : FitsOffset s before)
    (ok : Section before qs after bs) (fits : bs.length + 1 ≤ 131072) :
    FitsOffset s after := by
  cases ok with
  | none => exact prior
  | some _ amount tables data =>
    intro t eq;cases eq
    have := amountLength amount
    have := payloadLength data
    rw [List.length_append,List.length_append] at fits
    exact tablesSpan cap prior tables (by omega)

theorem blockSpan (cap : span ≤ s) (prior : FitsOffset s start.tables)
    (spec : Part c start h b out finish) (small : b.payload.length ≤ 131072) :
    FitsOffset s finish.tables := by
  cases spec with
  | raw => exact prior
  | coded _ eq lit seq _ _ =>
    have := literalLength lit
    rw [eq,List.length_append] at small
    exact sectionSpan cap prior seq (by omega)

theorem frameSpan {blocks : List Block} (cap : span ≤ s) (prior : FitsOffset s start.tables)
    (run : Decoded c start h blocks out finish) (ok : ∀ b ∈ blocks, b.payload.length ≤ 131072) :
    FitsOffset s finish.tables := by
  induction run with
  | nil => exact prior
  | cons head _ ih =>
    obtain ⟨le,more⟩ := List.forall_mem_cons.mp ok
    exact ih (blockSpan cap prior head le) more

theorem bounded {w : Nat} {blocks : List Block} (ok : BlockStream w blocks bs) :
    ∀ b ∈ blocks, b.payload.length ≤ 131072 := by
  induction ok with
  | last valid _ =>
    rw [List.forall_mem_singleton]
    exact Nat.le_trans valid.1.2.2.2 (Nat.min_le_right ..)
  | more valid _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨Nat.le_trans valid.1.2.2.2 (Nat.min_le_right ..),ih⟩

theorem fresh {w : Nat} {blocks : List Block} (ok : BlockStream w blocks bs)
    (run : Decoded c noTracks h blocks out finish) : FitsOffset span finish.tables :=
  frameSpan (Nat.le_refl _) (by intro _ eq;contradiction) run (bounded ok)

end RCompress.Zstd.Seq
