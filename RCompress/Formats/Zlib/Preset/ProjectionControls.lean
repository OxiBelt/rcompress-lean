import RCompress.Formats.Zlib.Preset.ProjectionTrade

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

structure Report where
  direct : Count
  compact : Count
  touched : Nat
  output : Nat
  deriving Repr, BEq

def report (t : Task) (m : Header) (k : Nat) (body : Bytes) (xs : List Image) : Report :=
  let a := measure (cached m.window k body) .absent xs
  let b := measure (screening m k t) .absent xs
  ⟨a,b,(positions t m.window).length,(Credit.bill t.tokens).size⟩

theorem comparison {t : Task} {body : Bytes} (form : Represents t body)
    (m : Header) (k : Nat) (xs : List Image) (yes : ready t m.window k) :
    let r := report t m k body xs
    r.direct.called = r.compact.called ∧ r.direct.positive = r.compact.positive ∧
    resolve (restore t m.window k) r.compact.answer = r.direct.answer ∧
    reconstructions r.compact.answer ≤ 1 ∧
    r.touched ≤ min r.output (min m.window 32768) ∧
    r.touched*r.compact.positive ≤ r.output*r.direct.positive := by
  have eq := sameWork m k xs form
  have size := (before yes).1
  obtain ⟨d,y,ok,_⟩ := envelope.mp yes
  have le : (positions t m.window).length ≤ (Credit.bill t.tokens).size := by
    rw [positions,Credit.planned ok,Credit.count ok]
    exact information ok
  have same : (measure (screening m k t) .absent xs).answer = Project.summarize t m.window k xs :=
    (instrument ..).1
  have raw : (measure (cached m.window k body) .absent xs).answer =
      Catalogue.evaluate m k body xs := (instrument ..).1
  refine ⟨eq.1.symm,eq.2.symm,?_,?_,Nat.le_min.mpr ⟨le,Nat.le_trans size (Nat.min_le_left ..)⟩,
    Nat.mul_le_mul le (Nat.le_of_eq eq.2)⟩
  · simp only [report,same,raw]
    exact exactTrial form m k xs
  · simp only [report,same]
    exact (once ..).1

end Project

end Catalogue

end RCompress.Zlib.Preset
