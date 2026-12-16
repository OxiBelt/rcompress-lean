import RCompress.Formats.Zstd.Templates.LiteralScheme

namespace RCompress.Zstd.Templates
open Wire Huffman

def engine (base : Literals.Scheme) (src : Group.Source) :=
  Group.withTrees (scheme base) src

def frame (base : Literals.Scheme) (src : Group.Source) (block : Nat) :=
  Group.frame (engine base src) block

theorem valid (base : Literals.Scheme) (src : Group.Source) (n : Nat)
    (xs : Bytes) (rule : WindowRule) :
    Stream (Group.profile rule) (frame base src n xs) xs ∧
    Zstd.decode (Group.profile rule) xs.length (frame base src n xs) = some xs :=
  ⟨Group.sound _ _ _ _,Group.roundtrip _ _ _ (Nat.le_refl _)⟩

theorem ceiling (base : Literals.Scheme) (src : Group.Source) (n : Nat) (xs : Bytes) :
    (frame base src n xs).length ≤ 6+xs.length+3*(Group.turns xs (Group.width n)+1) ∧
    (frame base src n xs).length ≤ (Group.frame (Group.engine src false) n xs).length :=
  ⟨Group.bound ..,Group.tree_frame ..⟩

theorem storage (base : Literals.Scheme) (src : Group.Source) (xs : Bytes) :
    (frame base src 131072 xs).length ≤ (encodePlain xs).length :=
  Group.plain_bound ..

theorem window (rule : WindowRule) :
    plainHeader.meaning.window = 131072 ∧
    plainHeader.meaning.window ≤ (Group.profile rule).maxWindow ∧
    (Group.profile rule).maxWindow = 8388608 := by
  rw [plain_header_meaning]
  change 131072 = 131072 ∧ 131072 ≤ httpMax ∧ httpMax = 8388608
  decide

end RCompress.Zstd.Templates
