import RCompress.Formats.Deflate.Coupled.TinyMetadata
import RCompress.Formats.Deflate.Learned.LearnedMinimal

import RCompress.Experiments.SmallTrees

namespace RCompress.Deflate.Coupled
open LZ Wire PrefixCode RCompress.Deflate.Dynamic RCompress.Deflate.Learned

def taller : Model := ⟨Short.b .three,Short.header .three,Short.header_spec .three⟩

def alphabet := [0,0,2,2] ++ List.replicate 13 0 ++ [1]
def metadata : Metadata := ⟨257,1,alphabet,by decide +kernel⟩
def narrow : Books := ⟨pairVector 253 257,[1],by decide +kernel,by decide +kernel⟩

def commands : List Run := [⟨18,127⟩,⟨18,104⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩]
def narrowHeader := metadata.bits ++ Script.write metadata commands

theorem checked : HeaderSpec .complete narrow narrowHeader := by
  have ok : metadata.valid .complete := by unfold Metadata.valid;decide +kernel
  have wire : Script.applyRuns metadata none commands =
      some (narrow.literals++narrow.distances) := by decide +kernel
  exact .trees (meta_encoding.mpr ⟨ok,rfl⟩) (by decide +kernel) rfl (Script.applies wire)
    (by decide +kernel)

def smaller : Model := ⟨narrow,narrowHeader,checked⟩

theorem taller_spec : Carries taller 253 ∧ usedBits taller 253 = 6 ∧
    taller.bitCount [.lit 253] = 93 := by
  rw [charged,show taller.fields.length = 84 from (Short.size .three).1]
  unfold Carries
  decide +kernel

theorem smaller_spec : Carries smaller 253 ∧ usedBits smaller 253 = 2 ∧
    smaller.bitCount [.lit 253] = 98 := by
  have len : smaller.fields.length = 93 := by
    change (metadata.bits ++ Script.write metadata commands).length = 93
    rw [List.length_append,meta_size,Script.priced]
    decide +kernel
  rw [charged,len]
  unfold Carries
  decide +kernel

theorem difference :
    (taller.raw [.lit 253]).length = 12 ∧ (smaller.raw [.lit 253]).length = 13 := by
  have lit : Expands limits [] [.lit 253] [253] := literals limits [] [253]
  have first := (Learned.emit lit (support.mpr taller_spec.1)).size.2
  have second := (Learned.emit lit (support.mpr smaller_spec.1)).size.2
  rw [first,second,taller_spec.2.2,smaller_spec.2.2]
  decide

/-- One final dynamic block with an arbitrary transmitted pair of data trees. -/
def Single (x : UInt8) (b : Model) (bytes : Bytes) (bits : Nat) :=
  ∃ ts, Spelling b [] [x] bytes ts bits

theorem unique {x : UInt8} {b : Model} {v : Bytes} {m : Nat} (ok : Single x b v m) :
    Carries b x ∧ m = b.bitCount [.lit x] ∧ v.length = (m+7)/8 := by
  obtain ⟨ts,yes⟩ := ok
  have fixed : ts = [.lit x] :=
    Round.literals_only yes.legal.1 (by simp)
  subst ts
  exact ⟨support.mp yes.legal.2,yes.size⟩

theorem realize {x : UInt8} {b : Model} (ok : Carries b x) :
    Single x b (b.raw [.lit x]) (b.bitCount [.lit x]) :=
  ⟨[.lit x],Learned.emit (literals limits [] [x]) (support.mpr ok)⟩

theorem separation :
    Single 253 taller (taller.raw [.lit 253]) 93 ∧
    Single 253 smaller (smaller.raw [.lit 253]) 98 ∧
    ∀ b v m, Single 253 b v m →
      93 ≤ m ∧ 12 ≤ v.length ∧ 2 ≤ usedBits b 253 ∧
      (usedBits b 253 = 2 → 98 ≤ m ∧ 13 ≤ v.length) := by
  refine ⟨taller_spec.2.2 ▸ realize taller_spec.1,
    smaller_spec.2.2 ▸ realize smaller_spec.1,?_⟩
  intro b v m ok
  obtain ⟨on,price,size⟩ := unique ok
  have low := global253 on
  have upper := isolated on
  have body := (pair on).1
  omega

end RCompress.Deflate.Coupled
