import RCompress.Formats.Zstd.Catalogue.InstalledPolicy

namespace RCompress.Zstd.Catalogue

variable {c : Contract} {es fs : List Entry} {t u : Book}

theorem validOrder (perm : es.Perm fs) : Valid c es ↔ Valid c fs := by
  rw [Valid,Valid,(perm.map Entry.slot).nodup_iff]
  simp only [perm.mem_iff]

theorem order (perm : es.Perm fs) (a : compile c es = .ok t) (b : compile c fs = .ok u) :
    installedPolicy c t = installedPolicy c u := by
  have point (i : Nat) : t[i]? = u[i]? := by
    apply Option.ext
    intro d
    rw [(complete a).2.2,(complete b).2.2,Holds,Holds]
    simp only [perm.mem_iff]
  exact congrArg (policy c) (funext point)

theorem reorder (perm : es.Perm fs) (a : compile c es = .ok t) :
    ∃ u, compile c fs = .ok u ∧ installedPolicy c t = installedPolicy c u ∧ u.size = t.size := by
  have valid := (validOrder perm).mp (complete a).1
  obtain ⟨u,b⟩ := (compiled ..).mpr valid
  exact ⟨u,b,order perm a b,by rw [(complete a).2.1,(complete b).2.1,perm.length_eq]⟩

theorem allConsumers {α : Type} (f : Policy → α) (perm : es.Perm fs)
    (a : compile c es = .ok t) (b : compile c fs = .ok u) :
    f (installedPolicy c t) = f (installedPolicy c u) := congrArg f (order perm a b)

end RCompress.Zstd.Catalogue
