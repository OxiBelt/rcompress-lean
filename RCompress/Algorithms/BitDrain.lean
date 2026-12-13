import RCompress.Spec.BitMachine

namespace RCompress.Wire.Machine

variable {σ α : Type} {m : Machine σ α} {s : σ} {bs head rest : Bits} {a : Action σ α} {out : List α}

def drain (m : Machine σ α) (s : σ) (bs : Bits) : Batch σ α :=
  match _got : m.read s bs with
  | none => ⟨s,bs,[]⟩
  | some (a,rest) => Batch.prepend a.emit.toList (m.drain a.next rest)
termination_by bs.length
decreasing_by exact shrink _got

theorem no_read (miss : m.read s bs = none) : m.drain s bs = ⟨s,bs,[]⟩ := by
  rw [drain];split <;> grind

theorem one (hit : m.read s bs = some (a,rest)) :
    m.drain s bs = Batch.prepend a.emit.toList (m.drain a.next rest) := by
  rw [drain];split <;> grind

theorem drained (m : Machine σ α) (s : σ) (bs : Bits) :
    let v := m.drain s bs
    m.read v.state v.rest = none ∧ v.output.length + v.rest.length ≤ bs.length := by
  cases hit : m.read s bs with
  | none => rw [no_read hit];exact ⟨hit,by simp⟩
  | some v =>
    obtain ⟨a,rest⟩ := v
    obtain ⟨stop,len⟩ := drained m a.next rest
    have := shrink hit
    have single : a.emit.toList.length ≤ 1 := by cases a.emit <;> simp
    rw [one hit]
    exact ⟨stop,by simp only [Batch.prepend,List.length_append];omega⟩
termination_by bs.length
decreasing_by apply shrink;assumption

theorem sound {s : σ} {bs : Bits} (done : m.done (m.drain s bs).state = true) :
    ∃ front, m.Trace s front (m.drain s bs).output ∧ bs = front ++ (m.drain s bs).rest := by
  cases hit : m.read s bs with
  | none => rw [no_read hit] at done ⊢;exact ⟨[],.stop done,rfl⟩
  | some v =>
    obtain ⟨a,rest⟩ := v
    rw [one hit] at done ⊢
    obtain ⟨h,take,eq⟩ := (m.exact s ..).mp hit
    obtain ⟨tail,valid,rem⟩ := sound (s := a.next) (bs := rest) done
    refine ⟨_,.push take valid,?_⟩
    exact eq.trans ((congrArg (h++·) rem).trans (List.append_assoc ..).symm)
termination_by bs.length
decreasing_by apply shrink;assumption

theorem Trace.complete (path : m.Trace s head out) (rest : Bits) :
    let v := m.drain s (head++rest)
    m.done v.state = true ∧ v.output = out ∧ v.rest = rest := by
  induction path with
  | stop done =>
    rw [List.nil_append,no_read (terminal done rest)]
    exact ⟨done,rfl,rfl⟩
  | @push s a front body xs step _ ih =>
    have read := (m.exact s ..).mpr ⟨_,step,(rfl : front++(body++rest) = _)⟩
    rw [List.append_assoc,one read]
    exact ⟨ih.1,congrArg (a.emit.toList++·) ih.2.1,ih.2.2⟩

theorem concatenated (m : Machine σ α) (s : σ) (bs more : Bits) :
    m.drain s (bs++more) =
      let v := m.drain s bs
      Batch.prepend v.output (m.drain v.state (v.rest++more)) := by
  cases hit : m.read s bs with
  | none => rw [no_read hit];simp [Batch.prepend]
  | some w =>
    obtain ⟨a,rest⟩ := w
    rw [one hit,one (read_extend hit more),concatenated m a.next rest more]
    simp [Batch.prepend,List.append_assoc]
termination_by bs.length
decreasing_by apply shrink;assumption

end RCompress.Wire.Machine
