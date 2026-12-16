import RCompress.Formats.Deflate.Coupled.TinyWitness

namespace RCompress.Deflate.Coupled.Catalogue
open LZ Wire PrefixCode RCompress.Deflate.Dynamic RCompress.Deflate.Learned

abbrev Id := Fin 24

def whereAt (j : Id) := if j.val = 0 then 0 else if j.val = 23 then 255 else 116+j.val
def byte (j : Id) := UInt8.ofNat (whereAt j)
def vector (j : Id) := pairVector (whereAt j) 257

theorem index (j : Id) : (byte j).toNat = whereAt j := by
  rw [byte,UInt8.toNat_ofNat',Nat.mod_eq_of_lt]
  unfold whereAt
  split <;> first | omega | (split <;> omega)

theorem allowed (j : Id) : shortIndex (byte j).toNat := by
  rw [index]
  unfold shortIndex whereAt
  split <;> first | omega | (split <;> omega)

theorem listed {x : UInt8} (short : shortIndex x.toNat) : ∃ j, byte j = x := by
  suffices ∃ j, whereAt j = x.toNat by
    obtain ⟨j,hit⟩ := this
    exact ⟨j,UInt8.toNat_inj.mp ((index j).trans hit)⟩
  rcases short with a|b|⟨c,d⟩
  · exact ⟨0,a.symm⟩
  · exact ⟨23,b.symm⟩
  · refine ⟨⟨x.toNat-116,by omega⟩,?_⟩
    simp only [whereAt]
    split <;> first | omega | (split <;> omega)

def run (n : Nat) : Run := ⟨18,n-11⟩
def one : Run := ⟨1,0⟩

def program (j : Id) : List Run :=
  let n := whereAt j
  if n = 0 then [one,run 117,run 138,one,one]
  else if n = 255 then [run 117,run 138,one,one,one]
  else [run n,one,run (255-n),one,one]

def m := Short.table .one

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem checked : ∀ i : Id, Script.applyRuns m none (program i) =
    some (vector i++[1]) ∧ Script.price m (program i) = 19 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem valid : ∀ i : Id, PrefixCode.Fits (vector i) 15 ∧ Legal .complete (vector i) [1] := by
  decide +kernel

def table (j : Id) : Books where
  literals := vector j
  distances := [1]
  left := (valid j).1
  right := by decide

def fields (j : Id) := m.bits ++ Script.write m (program j)

theorem head (j : Id) : HeaderSpec .complete (table j) (fields j) := by
  have fieldsOK : m.valid .complete := by unfold Metadata.valid;decide +kernel
  have low : whereAt j < 256 := by rw [← index];exact UInt8.toNat_lt _
  have size : (table j).literals.length = m.literals := vector_size low (Nat.le_refl _)
  exact .trees (meta_encoding.mpr ⟨fieldsOK,rfl⟩) size rfl (Script.applies (checked j).1) (valid j).2

def book (j : Id) : Model := ⟨table j,fields j,head j⟩

end RCompress.Deflate.Coupled.Catalogue
