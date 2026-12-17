import RCompress.Formats.Container.Profiles.PrunedDiagnostics
import RCompress.Formats.Container.Profiles.ConvertedCost

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

def readAll (p : Policy) (s : Brotli.Standard) (k cap : Nat) (parts : List Bytes) :=
  (guarded (Extraction.reader p s k)).packets cap parts

theorem sameReader (p : Policy) (q : Profile) (s : Brotli.Standard) (k : Nat) :
    Extraction.reader (under p q) s k = Extraction.reader p s k := by
  have update : Extraction.step (under p q) s = Extraction.step p s := by
    funext z x
    exact transitionEq ..
  rw [Extraction.reader,Extraction.reader,update]

theorem profileEq (p : Policy) (q : Profile) (s : Brotli.Standard) (k cap : Nat)
    (parts : List Bytes) :
    select q (readAll p s k cap parts) = Extraction.decode (under p q) s k cap parts := by
  rw [readAll,samePackets,projectPackets,Extraction.decode,Extraction.driver,sameReader]
  rfl

theorem recover (p : Policy) (s : Brotli.Standard) (k : Nat) (parts : List Bytes) :
    (select p.profile (readAll p s k full parts)).map Prod.fst =
      extract p s k parts.flatten := by
  rw [profileEq]
  exact Extraction.exact ..

theorem spec (p : Policy) (q : Profile) (s : Brotli.Standard) (k cap : Nat)
    (parts : List Bytes) (a : Archive) (j : Nat) :
    select q (readAll p s k cap parts) = some (a,j) ↔
      ∃ total peak, Extraction.Invoice (under p q) s parts.flatten a total peak ∧
        total+j = k ∧ peak ≤ cap := by
  rw [profileEq,Extraction.price]

theorem agreement (p : Policy) (s : Brotli.Standard) (k cap : Nat) (parts : List Bytes)
    (q r : Profile) {a b : Archive × Nat}
    (first : Extraction.decode (under p q) s k cap parts = some a)
    (second : Extraction.decode (under p r) s k cap parts = some b) : a = b := by
  rw [← profileEq] at first second
  generalize readAll p s k cap parts = result at first second
  cases result with
  | none => simp [select] at first
  | some pair =>
    obtain ⟨answer,out⟩ := pair
    simp only [select,Option.bind_eq_bind,Option.bind_some] at first second
    split at first <;> split at second <;> simp_all

end RCompress.Container.Profiles
