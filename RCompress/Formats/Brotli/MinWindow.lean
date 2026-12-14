import RCompress.Formats.Brotli.ProfileSource

namespace RCompress.Brotli.Resize

def Profile.minimum (a : Profile) := lower a.original a.demand

def minimize (ctx : ContextTables) (src : Sources) (shared : Bool) (k lanes : Nat) (xs : Bytes) :
    Option Bytes := do
  let (a,_) ← capture ctx src shared k xs
  return (a.patch xs a.minimum lanes).apply xs.toArray

variable {ctx : ContextTables} {src : Sources} {shared : Bool} {k lanes : Nat}
  {xs out data : Bytes}

theorem successful :
    (minimize ctx src shared k lanes xs).isSome = true ↔
      (decode ctx src shared k xs).isSome = true := by
  rw [minimize,← decode_eq]
  cases capture ctx src shared k xs <;> rfl

theorem preservation (hit : minimize ctx src shared k lanes xs = some data) :
    ∃ out a, capture ctx src shared k xs = some (a,out) ∧
      decode ctx src shared k data = some out ∧ data.length = a.price xs.length a.minimum ∧
      ∀ w, a.Allows shared w → a.minimum.bits ≤ w.bits := by
  obtain ⟨⟨a,ys⟩,got,done⟩ := Option.bind_eq_some_iff.mp hit
  cases done
  obtain ⟨valid,credit⟩ := sound got
  obtain ⟨target,least⟩ := valid.minimal
  obtain ⟨stream,len⟩ := valid.correct target lanes
  exact ⟨ys,a,got,decode_iff.mpr ⟨credit,stream⟩,len,least⟩

end RCompress.Brotli.Resize
