import RCompress.Formats.Zstd.Templates.PriceTies

namespace RCompress.Zstd.Templates
open Wire Huffman

def storedCost (n : Nat) := 3+n
def reuseCost (n : Nat) := 4+Literals.fee n+size n
def installCost (a : Pairs.Origin) (n : Nat) := reuseCost n + Reduction.bound a

theorem blockPrices (a : Pairs.Origin) (xs : Bytes) (last : Bool) :
    ((Plan.mk a false).block last xs).bytes.length = reuseCost xs.length ∧
    ((Plan.mk a true).block last xs).bytes.length = installCost a xs.length := by
  simp only [Plan.lengthBlock,cost_limit,installCost,reuseCost,↓reduceIte,Bool.false_eq_true]
  omega

def storedPair (n m : Nat) := 6+storedCost n+storedCost m

theorem total (a : Pairs.Origin) (xs ys : Bytes) :
    (install a xs ys).length = 6+installCost a xs.length+reuseCost ys.length := by
  rw [lengthInstall]
  simp only [Plan.cost,installCost,reuseCost,↓reduceIte,Bool.false_eq_true]
  omega

theorem crossover {a : Pairs.Origin} {xs ys : Bytes}
    (x : xs.length < 1024) (y : ys.length < 1024) :
    (install a xs ys).length < storedPair xs.length ys.length ↔
      10+Reduction.bound a < (xs.length+1)/2+(ys.length+1)/2 := by
  obtain ⟨a1,b1⟩ := (base xs.length).1 x
  obtain ⟨a2,b2⟩ := (base ys.length).1 y
  rw [total,installCost,reuseCost,reuseCost,storedPair,storedCost,storedCost]
  omega

end RCompress.Zstd.Templates
