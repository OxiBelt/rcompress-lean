import RCompress.Formats.Zstd.Templates.PayloadExtent

namespace RCompress.Zstd.Templates
open Wire Huffman

/-- The absent description reuses the current tree. -/
structure Plan where
  origin : Pairs.Origin
  fresh : Bool
  deriving Repr, DecidableEq, BEq

namespace Plan

def valid (p : Plan) (prior : Option Book) (xs : Bytes) :=
  Pairs.Valid p.origin xs ∧ (p.fresh = false → prior = some (Pairs.book p.origin))

def tag (p : Plan) := if p.fresh then 2 else 3
def tree (p : Plan) := if p.fresh then Reduction.fastHeader p.origin else []
def overhead (p : Plan) := p.tree.length

def write (p : Plan) (xs : Bytes) :=
  let data := p.tree ++ stream p.origin xs
  Literals.header p.tag xs.length data.length (Literals.layout xs.length) ++ data

def bill (p : Plan) (n : Nat) := Literals.fee n + (p.overhead+size n)

theorem cap (p : Plan) : p.overhead ≤ 14 := by
  rw [overhead,tree]
  split
  · have h := (Reduction.compactBound p.origin).2.2
    exact Nat.le_trans h.1 h.2
  · exact Nat.zero_le _

theorem length (p : Plan) (xs : Bytes) : (p.write xs).length = p.bill xs.length := by
  rw [write,List.length_append,List.length_append,streamSize,fee (show p.tree.length ≤ 14 from p.cap)]
  rfl

theorem spec {p : Plan} {old : Option Book} {xs : Bytes}
    (admit : p.valid old xs) (small : xs.length ≤ 131072) :
    Literals.Section old xs (some (Pairs.book p.origin)) (p.write xs) := by
  have yes := Pairs.support.mpr admit.1
  have allow := encodable small p.cap
  have eq : (Literals.packStreams (Pairs.book p.origin) (Literals.layout xs.length) xs).length =
      size xs.length := by rw [← packed admit.1,streamSize]
  rw [write,packed admit.1,tree,tag]
  cases h : p.fresh with
  | true =>
    simp only [↓reduceIte]
    exact Literals.fresh_spec old (Reduction.compactBound p.origin).1 yes small (by
      rw [List.length_append,eq]
      simpa only [overhead,tree,h,↓reduceIte] using allow)
  | false =>
    rw [admit.2 h]
    simp only [Bool.false_eq_true,↓reduceIte,List.nil_append]
    exact Literals.reuse_spec (by change 4 ≤ 11;decide) yes small (by
      rw [eq];simpa only [overhead,tree,h,Bool.false_eq_true,↓reduceIte,List.length_nil,
        Nat.zero_add] using allow)

end Plan

end RCompress.Zstd.Templates
