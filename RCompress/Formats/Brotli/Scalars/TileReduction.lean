import RCompress.Formats.Brotli.Scalars.MinimumMemory

namespace RCompress.Brotli.Scalars

namespace Mask

inductive Tree where
  | empty
  | leaf (a : Mask)
  | pair (l r : Tree)
  deriving Repr

namespace Tree

def leaves : Tree → List Mask
  | empty => []
  | leaf a => [a]
  | pair l r => l.leaves ++ r.leaves

def execute : Tree → Mask
  | empty => any
  | leaf a => a
  | pair l r => meet l.execute r.execute

def depth : Tree → Nat
  | empty | leaf _ => 0
  | pair l r => 1 + max l.depth r.depth

def work : Tree → Nat
  | empty | leaf _ => 0
  | pair l r => l.work+r.work+1

theorem spec (t : Tree) : t.execute = combine t.leaves := by
  induction t with
  | empty => rfl
  | leaf a => exact (unit a).symm
  | pair l r a b => rw [execute,leaves,a,b,append]

theorem covers (t : Tree) :
    t.leaves.length ≤ t.work+1 ∧ t.leaves.length ≤ 2^t.depth := by
  induction t with
  | empty => simp [leaves,work]
  | leaf => simp [leaves,work,depth]
  | pair l r a b =>
    have x := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.depth r.depth)
    have y := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.depth r.depth)
    rw [leaves,List.length_append,work,depth,Nat.add_comm 1,Nat.pow_succ]
    omega

theorem rearrange (t : Tree) {ps : List Mask} (ok : t.leaves.Perm ps) :
    t.execute = combine ps := by rw [spec,permute ok]

end Tree

end Mask

end RCompress.Brotli.Scalars
