import RCompress.Pipeline.ByteDrive

namespace RCompress.Wire.Machine
variable {σ α : Type} {m : Machine σ α} {s : σ} {bs : Bits} {c : Cursor σ}

def steps (m : Machine σ α) (s : σ) (bs : Bits) : Nat :=
  match _hit : m.read s bs with
  | none => 0
  | some (a,rest) => m.steps a.next rest + 1
termination_by bs.length
decreasing_by exact shrink _hit

theorem steps_eq {a rest} (hit : m.read s bs = some (a,rest)) :
    m.steps s bs = m.steps a.next rest + 1 := by rw [steps];split <;> grind

theorem steps_nil (hit : m.read s bs = none) : m.steps s bs = 0 := by rw [steps];split <;> grind

theorem accounting (m : Machine σ α) (s : σ) (bs : Bits) :
    let v := m.drain s bs
    v.output.length ≤ m.steps s bs ∧ m.steps s bs + v.rest.length ≤ bs.length := by
  cases hit : m.read s bs with
  | none => rw [no_read hit,steps_nil hit];exact ⟨Nat.le_refl _,by simp⟩
  | some v =>
    obtain ⟨a,r⟩ := v
    have := shrink hit
    have bound := accounting m a.next r
    have single : a.emit.toList.length ≤ 1 := by cases a.emit <;> simp
    rw [one hit,steps_eq hit]
    simp only [Batch.prepend,List.length_append] at *
    omega
termination_by bs.length
decreasing_by apply shrink;assumption

theorem new_steps (ok : m.Ready c) (extra : Bits) :
    m.steps c.state (c.pending++extra) ≤ extra.length := by
  cases hit : m.read c.state (c.pending++extra) with
  | none => rw [steps_nil hit];omega
  | some v =>
    obtain ⟨a,r⟩ := v
    have le := (m.accounting a.next r).2
    have := fresh ok.2.1 hit
    rw [steps_eq hit];omega

theorem suffix {more : Bits} (ok : m.Ready c)
    (done : m.done (m.drain c.state (c.pending++more)).state = true) :
    (m.drain c.state (c.pending++more)).rest.length < more.length := by
  cases hit : m.read c.state (c.pending++more) with
  | none => rw [no_read hit] at done;exact False.elim (Bool.noConfusion (ok.1.symm.trans done))
  | some v =>
    obtain ⟨a,r⟩ := v
    have lt := fresh ok.2.1 hit
    have le := (m.drained a.next r).2
    rw [one hit];simp only [Batch.prepend];omega

def Fits (m : Machine σ α) := ∀ s, m.bound s ≤ 57

theorem pending (small : m.Fits) (ok : m.Ready c) : c.pending.length ≤ 56 := by
  have := small c.state
  have := ok.2.2
  omega

theorem fits_byte (small : m.Fits) (ok : m.Ready c) (b : UInt8) :
    (c.pending++octet b).length ≤ 64 ∧
    m.steps c.state (c.pending++octet b) ≤ 8 ∧
    (m.drain c.state (c.pending++octet b)).output.length ≤ 8 := by
  have room := pending small ok
  have le := new_steps ok (octet b)
  have count := (m.accounting c.state (c.pending++octet b)).1
  rw [List.length_append,octet_length]
  rw [octet_length] at le
  omega

end RCompress.Wire.Machine
