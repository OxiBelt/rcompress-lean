import RCompress.Formats.Deflate.Coupled.ShortCatalogue

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

open RCompress.Deflate.Learned

abbrev Slot := Fin 5
def start (i : Slot) : Nat := [0,103,118,133,138][i.val]'(by simp)
def vector (i : Slot) := List.replicate (start i) 0 ++ List.replicate 15 4 ++
  List.replicate (241-start i) 0 ++ [4]

def alphabet := [2,0,3,3] ++ List.replicate 7 0 ++ [1]
def table : Metadata := ⟨257,1,alphabet,by decide +kernel⟩
def series : List Run := [⟨4,0⟩,⟨4,0⟩,⟨4,0⟩,⟨16,3⟩,⟨16,3⟩]

def program (i : Slot) : List Run :=
  let a := start i
  let codes := if a = 0 then series ++ [Catalogue.run 103,Catalogue.run 138]
    else [Catalogue.run a] ++ series ++ [Catalogue.run (241-a)]
  codes ++ [⟨4,0⟩,⟨0,0⟩]

set_option maxRecDepth 8192 in
theorem checked : ∀ i : Slot, Script.applyRuns table none (program i) =
    some (vector i++[0]) ∧ Script.price table (program i) = 35 := by decide +kernel

set_option maxRecDepth 8192 in
theorem valid : ∀ i : Slot, Fits (vector i) 15 ∧ Legal .complete (vector i) [0] ∧
    (vector i).length = 257 ∧ width (vector i) 256 = 4 := by decide +kernel

def books (i : Slot) : Books := ⟨vector i,[0],(valid i).1,by decide⟩
def fields (i : Slot) := table.bits ++ Script.write table (program i)

theorem header (i : Slot) : HeaderSpec .complete (books i) (fields i) := by
  have ok : table.valid .complete := by unfold Metadata.valid;decide +kernel
  exact .trees (meta_encoding.mpr ⟨ok,rfl⟩) (valid i).2.2.1 rfl
    (Script.applies (checked i).1) (valid i).2.1

def model (i : Slot) : Model := ⟨books i,fields i,header i⟩

theorem atSlot {i : Slot} {x : UInt8} (a : start i ≤ x.toNat) (b : x.toNat < start i+15) :
    Carries (model i) x ∧ (model i).bitCount [.lit x] = 96 := by
  have lit : width (vector i) x.toNat = 4 := by
    rw [PrefixCode.width,vector,List.getElem?_append_left (by simp;omega),
      List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by simpa),
      List.length_replicate,List.getElem?_replicate_of_lt (by omega),Option.getD_some]
  rw [charged]
  have len : (model i).fields.length = 85 := by
    change (table.bits ++ Script.write table (program i)).length = 85
    rw [List.length_append,meta_size,Script.priced,(checked i).2]
    rfl
  rw [len]
  change 0 < width (vector i) x.toNat ∧ 3+85+(width (vector i) x.toNat +
    width (vector i) 256) = _
  rw [lit,(valid i).2.2.2]
  decide

end RCompress.Deflate.Coupled.Band
