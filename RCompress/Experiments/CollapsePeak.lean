import RCompress.Cost.CollapseWork
import RCompress.Formats.Brotli.Store
import RCompress.Formats.Brotli.AuxSingle

namespace RCompress.Brotli.Run.Collapse
open Wire PrefixCode

def directHeader (d : Nat) := low 2 (Aux.bypass d) ++ fields (Aux.oneFields d)

theorem direct_read {d limit : Nat} (pos : 0 < d) (max : d ≤ 15)
    (cap : 2^d ≤ limit) (rest : Bits) :
    (prefixCode limit).run (directHeader d ++ rest) =
      some (.regular (directAlphabet d pos),rest) := by
  have small := Aux.skip_size (Aux.bypass_ok d)
  have inside : Aux.bypass d < 2^2 := by omega
  have ne : Aux.bypass d ≠ 1 := by
    have h := Aux.bypass_ok d;simp [Aux.skips] at h;omega
  have letters := (lengthCode (Aux.bypass d)).run_append
    (accept_of_run (Aux.one_read (by omega : d < 18)).2) rest
  have enough : 0 < d ∧ d ≤ 16 := by omega
  have done : read limit d rest = some (.regular (directAlphabet d pos),rest) := by
    rw [read,dite_eq_left enough]
    simp [payload,show d ≠ 16 by omega,value,show d < 16 by omega,cap]
  rw [decoder]
  simp only [optimized,Grammar.run_bind,Grammar.run_field,directHeader,List.append_assoc,
    readLow_emit inside,Option.bind_some,ne,↓reduceIte,letters]
  exact done

theorem active_peak (rest : Bits) :
    (directHeader 10).length = 32 ∧
    (prefixCode 1128).run (directHeader 10 ++ rest) =
      some (.regular (directAlphabet 10 (by decide)),rest) ∧
    (prefixCode 1023).run (directHeader 10 ++ rest) = none := by
  refine ⟨by decide +kernel,direct_read (by decide) (by decide) (by decide) rest,?_⟩
  have letters := (lengthCode 3).run_append
    (accept_of_run (Aux.one_read (by decide : 10 < 18)).2) rest
  have eq : Aux.bypass 10 = 3 := by decide +kernel
  rw [decoder]
  simp only [optimized,Grammar.run_bind,Grammar.run_field,directHeader,List.append_assoc,eq,
    readLow_emit (by decide : 3 < 2^2),Option.bind_some,show ¬3 = 1 by decide,↓reduceIte,letters]
  rfl

end RCompress.Brotli.Run.Collapse
