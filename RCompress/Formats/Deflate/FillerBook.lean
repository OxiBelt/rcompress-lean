import RCompress.Formats.Deflate.DirectScript
import RCompress.Cost.CompleteFloor
import RCompress.Formats.Deflate.SplicePiece

namespace RCompress.Deflate.Splice.Filler
open Wire LZ RCompress.Deflate.Dynamic

/-- Four constrained low bits of HLIT. The remaining bit is zero. -/
abbrev Hint := Fin 16
/-- Extra length over the minimum complete dynamic block. -/
abbrev Delta := Fin 8

def fields (e : Delta) :=
  if e.val = 0 then [1,0,2,3] ++ List.replicate 7 0 ++ [3]
  else if e.val = 1 then [1,0,3,2] ++ List.replicate 7 0 ++ [3]
  else [2,0,3,3] ++ List.replicate 7 0 ++ [1]

def ll (v : Hint) := List.replicate (241+v.val) 0 ++ List.replicate 16 4

theorem metadata : ∀ e : Delta, PrefixCode.Fits (scatter (fields e)) 7 :=
  by decide +kernel

theorem fits : ∀ v : Hint, PrefixCode.Fits (ll v) 15 := by decide +kernel

def desc (v : Hint) (e : Delta) : Metadata := ⟨257+v.val,1,fields e,metadata e⟩
def book (v : Hint) : Books := ⟨ll v,[0],fits v,by decide⟩

def positive (e : Delta) : List Run :=
  if e.val < 2 then [⟨4,0⟩,⟨16,2⟩,⟨16,2⟩,⟨16,2⟩]
  else
    List.replicate (e.val+2) ⟨4,0⟩ ++ [⟨16,5-e.val⟩,⟨16,8-max 5 e.val⟩]

def script (v : Hint) (e : Delta) : List Run :=
  [⟨18,117⟩,⟨18,102+v.val⟩] ++ positive e ++ [⟨0,0⟩]

def header (v : Hint) (e : Delta) :=
  (desc v e).bits ++ Script.write (desc v e) (script v e)

def data (v : Hint) (e : Delta) :=
  header v e ++ body (book v).ll (book v).dd []

def block (v : Hint) (e : Delta) : Piece := .dynamic (data v e)

theorem live : ∀ v : Hint, Legal .complete (ll v) [0] := by decide +kernel

theorem endCode : ∀ v : Hint, (book v).ll.word 256 = high 4 (15-v.val) :=
  by decide +kernel

theorem valid (v : Hint) (e : Delta) : (desc v e).valid .complete := by
  have bounds : ∀ i : Delta, (fields i).length = 12 ∧
      (fields i).all (fun x => x < 8) = true ∧ PrefixCode.used (scatter (fields i)) 7 = 128 :=
    by decide +kernel
  obtain ⟨len,size,full⟩ := bounds e
  exact ⟨Nat.le_add_right ..,by change 257+v.val ≤ 286;omega,
    Nat.le_refl _,by change 1 ≤ 32;decide,
    by change 4 ≤ (fields e).length;omega,
    by change (fields e).length ≤ 19;omega,
    fun x mem => of_decide_eq_true (List.all_eq_true.mp size _ mem),.inr full⟩

theorem paid : ∀ v : Hint, ∀ e : Delta, Script.price (desc v e) (script v e) = 33+e.val :=
  by decide +kernel

theorem applied : ∀ v : Hint, ∀ e : Delta,
    Script.applyRuns (desc v e) none (script v e) = some (ll v++[0]) :=
  by decide +kernel

theorem trees (v : Hint) (e : Delta) : HeaderSpec .complete (book v) (header v e) := by
  have size : (ll v).length = 257+v.val := by simp [ll];omega
  exact .trees (meta_encoding.mpr ⟨valid v e,rfl⟩) size rfl
    (Script.applies (applied v e)) (live v)

theorem silent (v : Hint) (e : Delta) : Spells .complete (block v e) [] :=
  .dynamic (trees v e) (body_encoding.mpr ⟨⟨(live v).1,by simp⟩,rfl⟩)

theorem price (v : Hint) (e : Delta) (p : Nat) (last : Bool) :
    ((block v e).bits p last).length = 90+e.val := by
  have count : ∀ i : Delta, (fields i).length = 12 := by decide +kernel
  have metaSize : (desc v e).bits.length = 50 := by
    rw [meta_size]
    change 14+(fields e).length*3 = 50
    rw [count]
  simp only [block,Piece.bits,data,header,List.length_cons,List.length_append,metaSize,Script.priced,
    paid,body,emit,endCode,high_length]
  omega

end RCompress.Deflate.Splice.Filler
