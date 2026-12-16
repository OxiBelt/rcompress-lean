import RCompress.Formats.Zstd.Templates.PhaseChanges

namespace RCompress.Zstd.Templates
open Wire Huffman

def Plan.block (p : Plan) (last : Bool) (xs : Bytes) : Block :=
  let bytes := p.write xs ++ [0]
  ⟨last,2,bytes.length,bytes⟩

def Plan.installed (p : Plan) (s : Tracks) := {s with tree := some (Pairs.book p.origin)}

theorem Plan.lengthBlock (p : Plan) (last : Bool) (xs : Bytes) :
    (p.block last xs).bytes.length = 4+p.bill xs.length := by
  rw [Block.length]
  simp only [Plan.block,List.length_append,p.length,List.length_singleton]
  omega

theorem Plan.byteCap (p : Plan) {n : Nat} (lim : n ≤ 131072) :
    p.bill n + 1 ≤ 65566 := by
  have header := p.cap
  have s : Templates.size n ≤ 65546 := by
    unfold Templates.size
    split
    · exact (Pairs.block_bound lim).2.2
    · unfold Pairs.size;omega
  have small : Literals.fee n ≤ 5 := by unfold Literals.fee;split <;> first | omega | (split <;> omega)
  unfold bill
  omega

theorem amount {old : Option Seq.Tables} : Seq.Section old [] old [0] :=
  .none (.small (by decide) (by constructor <;> decide +kernel))

end RCompress.Zstd.Templates
