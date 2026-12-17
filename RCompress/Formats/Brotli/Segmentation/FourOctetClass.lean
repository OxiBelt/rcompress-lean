import RCompress.Formats.Brotli.Segmentation.JointExecution
import RCompress.Formats.Brotli.Segmentation.ComponentProducts

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

/-- Five equivalence classes of boundary requests. Only use the
    representative for classification, never as replacement payload. -/
def kind (x : UInt8) :=
  if x < 192 then 0 else if x < 224 then 1 else if x < 240 then 2 else if x < 248 then 3 else 4

def byte (i : Nat) : UInt8 :=
  if i = 0 then 65 else if i = 1 then 192 else if i = 2 then 224 else if i = 3 then 240 else 248

theorem kinds : ∀ x : UInt8, kind x < 5 ∧ Joint.tag (byte (kind x)) = Joint.tag x :=
  by decide +kernel

theorem unkind {i : Nat} (lo : i < 5) : kind (byte i) = i := by
  have h : ∀ j : Fin 5, kind (byte j.val) = j.val := by decide
  exact h ⟨i,lo⟩

def symbol (xs : Bytes) (i : Nat) := kind (xs[i]?.getD 0)
def code (xs : Bytes) := encode 5 (symbol xs) 4
def sample (c : Nat) : Bytes := List.ofFn fun i : Fin 4 => byte (digit 5 c i.val)

theorem bound (xs : Bytes) : Bounded 5 (symbol xs) 4 := fun _ _ => (kinds _).1

theorem small (xs : Bytes) : code xs < 625 := limit (bound xs)

theorem size (c : Nat) : (sample c).length = 4 := List.length_ofFn

theorem get {c i : Nat} (hi : i < 4) : symbol (sample c) i = digit 5 c i := by
  have live : i < (sample c).length := (size c).symm ▸ hi
  rw [symbol,List.getElem?_eq_getElem live,Option.getD_some]
  simp only [sample,List.getElem_ofFn]
  exact unkind (indexBound (by decide) _ _)

theorem inverse {c : Nat} (lo : c < 625) : code (sample c) = c :=
  (same (n := 4) (d := 5) (f := symbol (sample c)) (g := digit 5 c)
    (fun i h => get h)).trans (repack (by decide) lo)

theorem norm {xs : Bytes} (len : xs.length = 4) :
    sample (code xs) = xs.map (fun b => byte (kind b)) := by
  apply List.ext_getElem
  · simp [size,len]
  · intro i left right
    have hi : i < 4 := by simpa [size] using left
    have low : i < xs.length := by omega
    simp only [sample,List.getElem_ofFn,List.getElem_map,code,Segment.read (bound xs) hi,
      symbol,List.getElem?_eq_getElem low,Option.getD_some]

theorem request_eq (op : Rewrite) (b : UInt8) :
    request op (byte (kind b)) = request op b := by
  cases op with
  | ferment => exact congrArg Prod.snd (kinds b).2
  | shift _ => exact congrArg Prod.fst (kinds b).2

end Tile

end RCompress.Brotli.Segment
