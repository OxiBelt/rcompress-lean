import RCompress.Experiments.WideWitness
import RCompress.Formats.Zstd.SeqHeader

namespace RCompress.Zstd.FSE.Wide
open RCompress.Zstd.Seq

variable {b cap : Nat} {bs tail : Bytes} {prior : Option Table}

theorem wide_ok (lo : 2 ≤ b) (prior : Option Table) (tail : Bytes) :
    readColumn ofc prior 2 (bytes b++tail) = some (build 5 (weights b),tail) :=
  column_iff.mpr ⟨_,ColumnSpec.normalized (config := ofc) (d := description b) (.inl rfl) (model lo),rfl⟩

theorem tight (lo : 2 ≤ b) :
    (∃ table, readColumn (ofThrough cap) prior 2 (bytes b++tail) = some (table,tail))
      ↔ symbolBudget b ≤ cap+1 := by
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨front,spec,eq⟩ := column_iff.mp hit
    have same := List.append_cancel_right eq
    subst front
    cases spec with
    | @normalized d _ k allow valid =>
      have eq : k = cap+1 := by simpa [Column.admits,ofThrough,ofc,eq_comm] using allow
      subst k
      have old := (model lo).read []
      have expanded := valid.resize (n := symbolBudget b)
        (Nat.le_trans valid.bound (by rw [(sizes lo).1];exact Nat.le_refl _))
      have parsed : readDescription 8 (symbolBudget b) (bytes b++[]) = some (d,[]) := expanded.read []
      rw [old] at parsed;cases parsed
      exact (sizes lo).2 ▸ valid.valid.2.2.2.1
  · intro enough
    exact ⟨_,column_iff.mpr ⟨_,.normalized (Or.inr rfl)
      ((model lo).resize (n := cap+1) (by rw [(sizes lo).2];exact enough)),rfl⟩⟩

end RCompress.Zstd.FSE.Wide
