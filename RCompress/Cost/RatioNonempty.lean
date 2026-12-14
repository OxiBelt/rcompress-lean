import RCompress.Cost.RatioSharp

namespace RCompress.Zstd.Compact.Ratio

def nonempty (n : Nat) := history::numeric n

theorem nonempty_wire (n : Nat) : BlockStream 131072 (nonempty n) (body (nonempty n)) :=
  .more (Block.shape_iff.mpr ⟨by unfold Block.Valid;decide,rfl⟩) rfl (silent_wire n)

theorem prefixed (n : Nat) : decodeWith .numeric http 4 (input (nonempty n)) = some (zeros 4) := by
  have first : AllowsPart .numeric ctx noTracks [] history (zeros 4) noTracks :=
    .raw (.rle false 4 0) (by decide)
  have exec := Execution.cons first (blank n (zeros 4))
  rw [List.append_nil] at exec
  exact decode_with.mpr ⟨accepted (nonempty_wire n) exec,by decide⟩

theorem extra_size (b : Block) (bs : List Block) :
    (input (b::bs)).length = (input bs).length+b.bytes.length := by
  simp only [input,body,List.flatMap_cons,List.length_append];omega

theorem price (n : Nat) :
    (input (nonempty n)).length = 18+8*n ∧
    (input ((nonempty n).map (patch .numeric))).length = 15+5*n := by
  have unchanged : patch .numeric history = history := rfl
  have sz : history.bytes.length = 4 := by decide +kernel
  have := silent_rates n
  simp only [nonempty,List.map_cons,extra_size,unchanged,sz];omega

theorem approach_nonempty (d : Nat) :
    ∃ xs ys, decodeWith .numeric http 4 xs = some [0,0,0,0] ∧
      project .numeric xs = some ys ∧
      8*ys.length = 5*xs.length+30 ∧ 30*d < xs.length := by
  refine ⟨_,_,prefixed (4*d),once (nonempty_wire _) .numeric,?_,?_⟩ <;>
    have := price (4*d) <;> omega

end RCompress.Zstd.Compact.Ratio
