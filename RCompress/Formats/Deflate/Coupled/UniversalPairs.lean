import RCompress.Formats.Deflate.Coupled.ShortCatalogue

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

inductive Extra where
  | pure | direct | same | short
  deriving Repr, DecidableEq

def palette : Extra → List Nat
  | .pure => [0,0,1,0]
  | .direct => [0,0,2,2]
  | .same => [2,0,2,0]
  | .short => [0,2,2,0]

def metadata (c : Extra) : Metadata :=
  ⟨257,1,palette c ++ List.replicate 13 0 ++ [1],by cases c <;> decide +kernel⟩

def leftOver (n : Nat) : List Run :=
  if n ≤ 2 then List.replicate n ⟨0,0⟩ else [⟨17,n-3⟩]

def gap (n : Nat) : List Run :=
  if n ≤ 10 then leftOver n
  else if n ≤ 138 then [Catalogue.run n]
  else if n ≤ 148 then
    if 141 ≤ n ∧ n ≤ 144 then [Catalogue.run 138,⟨16,n-141⟩]
    else Catalogue.run 138 :: leftOver (n-138)
  else [Catalogue.run 117,Catalogue.run (n-117)]

def edge (i : Nat) := min i (255-i)
def excess (i : Nat) := max i (255-i)-138
def slack (i : Nat) := min (edge i) (excess i)

def mode (i : Nat) : Extra :=
  if slack i = 0 ∨ 10 < slack i then .pure
  else if slack i ≤ 2 then .direct
  else if excess i ≤ 6 then .same else .short

def program (i : Nat) :=
  gap i ++ [Catalogue.one] ++ gap (255-i) ++ [Catalogue.one,Catalogue.one]

def fields (i : Nat) :=
  let m := metadata (mode i)
  m.bits ++ Script.write m (program i)

theorem complete (i : Nat) (lo : i < 256) :
    Fits (pairVector i 257) 15 ∧ Legal .complete (pairVector i 257) [1] := by
  have max : ∀ w ∈ pairVector i 257, w ≤ 15 := by
    simp only [pairVector,List.mem_append,List.mem_replicate,List.mem_singleton]
    omega
  have full : used (pairVector i 257) 15 = 2^15 := by
    rw [← mass_sum max]
    simp [pairVector,List.map_replicate,List.sum_replicate_nat,scaledUnit]
  have endCode := vector_at (n := 257) (k := 256) lo (by decide) (by decide)
  refine ⟨⟨Nat.le_of_eq full,max⟩,?_,.inr (.inl full),by decide⟩
  simp [width,endCode]

def books (x : UInt8) : Books :=
  ⟨pairVector x.toNat 257,[1],(complete _ x.toNat_lt).1,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem covers : ∀ j : Fin 256, Script.applyRuns (metadata (mode j.val)) none (program j.val) =
    some (pairVector j.val 257 ++ [1]) := by decide +kernel

theorem header (x : UInt8) : HeaderSpec .complete (books x) (fields x.toNat) := by
  have ok (c : Extra) : (metadata c).valid .complete := by
    cases c <;> unfold Metadata.valid <;> decide +kernel
  exact .trees (meta_encoding.mpr ⟨ok _,rfl⟩) (vector_size x.toNat_lt (by decide : 257 ≤ 257))
    rfl (Script.applies (covers ⟨x.toNat,x.toNat_lt⟩)) (complete _ x.toNat_lt).2

def model (x : UInt8) : Learned.Model := ⟨books x,fields x.toNat,header x⟩

end RCompress.Deflate.Coupled.Pairs
