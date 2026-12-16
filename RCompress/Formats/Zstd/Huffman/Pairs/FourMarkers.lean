import RCompress.Formats.Zstd.Huffman.Pairs.FourLengths

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

variable {n : Nat} {raw u v s t : Bytes}

def bundle (x y z w : Option Bytes) : Option Bytes := do
  let a ← x
  let b ← y
  let c ← z
  let d ← w
  return a ++ b ++ c ++ d

theorem bundle_valid (x y z w : Option Bytes) :
    (bundle x y z w).isSome = (x.isSome && y.isSome && z.isSome && w.isSome) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem onParts (a : Origin) (p : Split n raw u v s t) (start : 6 ≤ n)
    (len : width n < 2^(8*2)) :
    readFour (book a).alphabet n raw = bundle
      (read a (chunk n) u) (read a (chunk n) v) (read a (chunk n) s)
      (read a (lastCount n) t) := by
  rw [p.ordered,preceded start len]
  simp only [lanes,cut_first p.first,Option.bind_eq_bind,Option.bind_some,
    cut_first p.second,cut_first p.third,bundle]

def endFlag (n : Nat) (bs : Bytes) := flag n (bs.getLast?.getD 0)

theorem validParts (a : Origin) (p : Split n raw u v s t) (start : 6 ≤ n)
    (len : width n < 2^(8*2)) :
    (readFour (book a).alphabet n raw).isSome =
      (endFlag (chunk n) u && endFlag (chunk n) v && endFlag (chunk n) s &&
        endFlag (lastCount n) t) := by
  rw [onParts a p start len,bundle_valid]
  simp only [read,exact_check,check,p.first,p.second,p.third,p.fourth,width,
    beq_self_eq_true,Bool.true_and,endFlag]

end RCompress.Zstd.Huffman.Pairs
