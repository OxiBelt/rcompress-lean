import RCompress.Cost.PriceIndex

namespace RCompress.Brotli.Bridge.Spectrum
open Wire PhaseMap

variable {e : Environment} {h out : History} {rows : List Row}
  {ss : List Resize.Site} {b : Nat}

def encode (b : Nat) (rs : List Row) := rank b (tag rs)

theorem stored (ok : Program e h out rows ss)
    (small : (serialize ⟨16,false⟩ rows).length ≤ b) :
    encode b rows < classes b ∧ unrank b (encode b rows) = tag rows := by
  rw [size16] at small
  exact dense ⟨(attainable ok).2,by omega⟩

theorem repriced (ok : Program e h out rows ss)
    (small : (serialize ⟨16,false⟩ rows).length ≤ b)
    {w : Window} (valid : w.Valid false) :
    answer (unrank b (encode b rows)) w.wire.length = (serialize w rows).length := by
  have mode : w.large = false := by
    have f := valid.2
    cases k : w.large <;> simp [k] at f ⊢
  rw [(stored ok small).2,answer_id rows valid mode]

/-- Lower bound even when only programs working at every window
    and dictionary with no reference sites must be represented. -/
theorem minimum (pos : 0 < b) {m : Nat} (store : List Row → Fin m)
    (retain : ∀ a z, Universal a → Universal z →
      (serialize ⟨16,false⟩ a).length ≤ b → (serialize ⟨16,false⟩ z).length ≤ b →
      store a = store z → OrdinarySame a z) : classes b ≤ m := by
  let pick (i : {i : Nat // Possible b i}) := (reachable i.property.1).choose
  have sound (i : {i : Nat // Possible b i}) :
      Universal (pick i) ∧ tag (pick i) = i.val ∧
      (serialize ⟨16,false⟩ (pick i)).length ≤ b := by
    obtain ⟨ok,eq⟩ := (reachable i.property.1).choose_spec
    refine ⟨ok,eq,?_⟩
    rw [size16,show tag (pick i) = _ from eq]
    exact i.property.2
  apply (index b pos).minimum (fun i => (store (pick i)).val) _ m
  · exact fun i => (store (pick i)).isLt
  · intro i j same
    obtain ⟨a,s,t⟩ := sound i
    obtain ⟨z,u,v⟩ := sound j
    have all := retain _ _ a z t v (Fin.ext same)
    exact Subtype.ext (s.symm.trans ((tag_iff.mpr all).trans u))

theorem linear (large : 9 ≤ b) : classes b = 3*b-12 := by unfold classes; omega

end RCompress.Brotli.Bridge.Spectrum
