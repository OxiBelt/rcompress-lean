import RCompress.Cost.LiteralRegret
import RCompress.Algorithms.AliasMask

namespace RCompress.Zstd.Literals

/-- A replaceable literal policy for an arbitrary block parser. -/
structure Scheme where
  select : Option Huffman.Book → Bytes → Offer
  valid : ∀ old xs, xs.length ≤ 131072 → (select old xs).Valid old xs

def trained : Scheme := ⟨adaptive,fun old _ cap => adaptive_ok cap old⟩

end RCompress.Zstd.Literals

namespace RCompress.Zstd.Group

def identity : Source := ⟨List.map LZ.Token.lit,fun _ => LZ.literals ..⟩

def treeOffer (scheme : Literals.Scheme) (src : Source) (old : Tracks) (xs : Bytes) : Offer :=
  let ts := src.tokens xs
  let lit := scheme.select old.tree (pool ts)
  let qs := groups 0 ts
  let values := (DP.coded true old.repeats qs).getD qs
  ⟨lit.data ++ pack values,⟨endpoint old.repeats qs,lit.next,tables old.tables qs⟩⟩

theorem tree_ok (scheme : Literals.Scheme) (src : Source) (old : Tracks) (xs : Bytes)
    (bound : xs.length ≤ 131072) : (treeOffer scheme src old xs).Sound old xs := by
  intro rule h last
  have direct := projected src rule old.repeats h bound
  obtain ⟨run,_,wire,_,_⟩ := section_ok true old.tables direct bound
  have lit := scheme.valid old.tree (literals src xs) (by have := count direct;omega)
  simp only [treeOffer,DP.coded_eq]
  exact .coded rfl rfl lit.1 wire run bound

def withTrees (scheme : Literals.Scheme) (src : Source) : Engine :=
  ⟨treeOffer scheme src,tree_ok scheme src⟩

theorem tree_local (scheme : Literals.Scheme) (src : Source) (old : Tracks) (xs : Bytes)
    (small : xs.length ≤ 131072) :
    ((withTrees scheme src).propose old xs).payload.length ≤
      ((engine src true).propose old xs).payload.length := by
  have ok := scheme.valid old.tree (literals src xs) (by have := (charges src small).2.1;omega)
  simp only [withTrees,treeOffer,engine,propose,DP.coded_eq,optimize,↓reduceIte,List.length_append]
  exact Nat.add_le_add (Nat.le_trans (Nat.le_of_eq ok.2.1) ok.2.2) (Nat.le_refl _)

theorem tree_cover (scheme : Literals.Scheme) (src : Source) :
    Covers (withTrees scheme src) (engine src false) := by
  intro s t xs le
  exact Nat.le_trans (tree_local scheme src s xs le) (explicit_bound src true s t xs le)

theorem tree_frame (scheme : Literals.Scheme) (src : Source) (n : Nat) (xs : Bytes) :
    (frame (withTrees scheme src) n xs).length ≤ (frame (engine src false) n xs).length :=
  frame_mono (tree_cover scheme src) n xs

theorem tree_roundtrip (scheme : Literals.Scheme) (src : Source) (n : Nat) (xs : Bytes)
    (rule : WindowRule) :
    decode (profile rule) xs.length (frame (withTrees scheme src) n xs) = some xs :=
  roundtrip _ _ _ (Nat.le_refl _)

end RCompress.Zstd.Group
