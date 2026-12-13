import RCompress.Formats.Brotli.Staged.Assembly
import RCompress.Formats.Brotli.Staged.FineSwitch

namespace RCompress.Brotli.Staged.Fine
open Wire Script

def fields : Method where
  switching := categoryReader
  modes := vector 2
  contexts := context
  books := fun n k => repeated (tree n) [] k
  distances := fun p k => repeated (distance p) [] k

def costs : Price := ⟨325,256,33061,2341,275*256,723*256,1147*256⟩

theorem supported (flag : Bool) : Works fields flag width costs := by
  refine ⟨category_ok,fun _ bound => one (Nat.le_trans bound (by decide)),small_ok,?_,?_,?_,?_,?_,?_⟩
  · intro n hi;exact (vector_ok (by decide : 2 ≤ width)).weaken hi
  · intro n t size lo hi
    exact (context_ok (n := n) lo hi).weaken (by simp only [costs];omega)
  · intro n t size lo hi
    exact (context_ok (n := n) lo hi).weaken (by simp only [costs];omega)
  · intro n bound
    exact ((tree_ok (by decide : 256 ≤ 2048)).many n).weaken (Nat.mul_le_mul_left _ bound)
  · intro n bound
    exact ((tree_ok (by decide : 704 ≤ 2048)).many n).weaken (Nat.mul_le_mul_left _ bound)
  · intro d _ _ _ cap n size
    exact (((distance_ok cap).many n).congr (distribute _ _ _)).weaken (Nat.mul_le_mul_left _ size)

def read (large : Bool) := Script.drive width (fields.plan large)

theorem exact (large : Bool) (parts : List Bits) :
    (read large parts).result = (coding large).run parts.flatten :=
  (supported large).model.refines parts

theorem bound (large : Bool) (parts : List Bits) :
    let a := (read large parts).stats
    a.successes+a.misses ≤ 585757 + max 1 parts.length ∧
    a.saved ≤ 23*max 1 parts.length ∧ a.peak ≤ 23 :=
  ((supported large).model.drive parts).calls

end RCompress.Brotli.Staged.Fine
