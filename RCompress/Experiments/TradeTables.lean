import RCompress.Formats.Shared.TrimAvailable
import RCompress.Experiments.Shared

namespace RCompress.Shared.Sharp
open Wire Brotli Retention Experiments.SharedVectors

/-- Two four-byte words and the identity transform, no context override.
    The witness is independent of the externally supplied built-in data. -/
def tables : Tables := ⟨[words "abcd" "efgh"],[simple],Bindings.standard⟩
def table : Dictionary := ⟨(words "abcd" "efgh").expand,simple.expand⟩
def text : Bytes := [97,98,99,100]

def file (n : Nat) : File := ⟨List.replicate (size n-size 10) 0,tables⟩
def limit (b : Bool) := if b then 62 else 24
def distance (n : Nat) := size n+1

theorem valid_tables : tables.Valid := by
  let f : File := ⟨[],tables⟩
  have read : File.read false f.put = some f := by unfold f;decide +kernel
  exact (File.read_iff.mp read).1.2

theorem legal {b : Bool} {n : Nat} (hi : n ≤ limit b) :
    (file n).Valid b := by
  refine ⟨?_,valid_tables⟩
  simp only [file,List.length_replicate]
  have enough := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  unfold size maxPrefix
  unfold limit at enough
  omega

theorem includes (s : Standard) (n ctx : Nat) :
    ((file n).compile s).order ctx = some [table] := by
  rfl

theorem lookup : Static 4 [table] 0 text :=
  .first (Dictionary.get_iff.mp (by decide +kernel))

theorem seed (s : Standard) (n : Nat) :
    ((file n).compile s).lz.size = size n-size 10 := by
  simp [File.compile,file]

def params (b : Bool) : Distances := ⟨0,0,b⟩

theorem allowed {n : Nat} {b : Bool} (lo : 10 ≤ n) (hi : n ≤ limit b) :
    (params b).allowed (One.tag (distance n)) := by
  have all : ∀ b : Bool, ∀ i : Fin 63, 10 ≤ i.val → i.val ≤ limit b →
      (params b).allowed (One.tag (distance i.val)) := by decide +kernel
  have le : limit b ≤ 62 := by cases b <;> decide
  exact all b ⟨n,by omega⟩ lo hi

end RCompress.Shared.Sharp
