import RCompress.Formats.Brotli.Scalars.ScalarRelation

namespace RCompress.Brotli.Scalars

theorem assembledLength (s : Fixed) (a b : Nat) :
    (assemble s a).length = (assemble s b).length := by
  cases s <;> rfl

theorem leadAssembled (s : Fixed) (a b : Nat) :
    lead ((assemble s a).headD 0) = lead ((assemble s b).headD 0) := by
  cases s with
  | passthrough raw => rfl
  | seven =>
    have each (n : Nat) : lead ((assemble .seven n).headD 0) = .one := by
      apply (classifies _).1.mpr
      simp only [assemble,List.headD_cons,UInt8.toNat_ofNat'];omega
    exact (each a).trans (each b).symm
  | eleven c =>
    have each (n : Nat) : lead ((assemble (.eleven c) n).headD 0) = .two := by
      apply (classifies _).2.1.mpr
      simp only [assemble,List.headD_cons,UInt8.toNat_ofNat'];omega
    exact (each a).trans (each b).symm
  | sixteen c d =>
    have each (n : Nat) : lead ((assemble (.sixteen c d) n).headD 0) = .three := by
      apply (classifies _).2.2.1.mpr
      simp only [assemble,List.headD_cons,UInt8.toNat_ofNat'];omega
    exact (each a).trans (each b).symm
  | twentyOne c d e =>
    have each (n : Nat) : lead ((assemble (.twentyOne c d e) n).headD 0) = .four := by
      apply (classifies _).2.2.2.1.mpr
      simp only [assemble,List.headD_cons,UInt8.toNat_ofNat'];omega
    exact (each a).trans (each b).symm

theorem extent (n : Nat) (xs : Bytes) : (move n xs).length = xs.length :=
  (assembledLength _ _ (image xs).value).trans (congrArg List.length (reconstruct xs))

theorem stable (n : Nat) (xs : Bytes) :
    need ((move n xs).headD 0) = need (xs.headD 0) := by
  have eq := leadAssembled (image xs).shape ((image xs).value+n) (image xs).value
  change lead ((move n xs).headD 0) = lead ((restore (image xs)).headD 0) at eq
  rw [reconstruct] at eq
  exact congrArg Lead.bytes eq

end RCompress.Brotli.Scalars
