import RCompress.Formats.Brotli.Staged.Assembly

namespace RCompress.Brotli.Staged
open Wire Wire.Script

def trees : Method where
  switching := ask .category category
  modes := fun n => ask .modes (Grammar.fields 2 n)
  contexts := map
  books := fun n k => repeated (ask .book (prefixCode n)) [] k
  distances := bookset

def treeCost : Price := ⟨1,1,16387,1027,256,256,256⟩

theorem supported (flag : Bool) : Works trees flag (width flag) treeCost := by
  refine ⟨cat,field,few,fun _ le => modes le,?_,?_,?_,?_,?_⟩
  · intro n t cap lo hi
    exact (map_ok (n := n) lo hi).weaken (by change n+3 ≤ 16387;omega)
  · intro n t cap lo hi
    exact (map_ok (n := n) lo hi).weaken (by change n+3 ≤ 1027;omega)
  · intro n bound
    exact (grouped (by decide : 0 < 256) (by decide) n).weaken bound
  · intro n bound
    exact (grouped (by decide : 0 < 704) (by decide) n).weaken bound
  · intro d physical low hi small n size
    exact (groupOK (n := n) physical (by omega) hi small).weaken size

def plan := trees.plan
def reads := treeCost.total

theorem model (large : Bool) : Models (width large) reads (plan large) (coding large) :=
  (supported large).model

def read (large : Bool) := Script.drive (width large) (plan large)

theorem exact (large : Bool) (parts : List Bits) :
    (read large parts).result = (coding large).run parts.flatten :=
  (model large).refines parts

theorem bound (large : Bool) (parts : List Bits) :
    let a := (read large parts).stats
    a.successes+a.misses ≤ 18190 + max 1 parts.length ∧
    a.saved ≤ (width large-1)*max 1 parts.length ∧ a.peak ≤ width large-1 :=
  ((model large).drive parts).calls

end RCompress.Brotli.Staged
