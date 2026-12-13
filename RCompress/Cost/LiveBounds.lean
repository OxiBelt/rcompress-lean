import RCompress.Formats.Deflate.LiveRead

namespace RCompress.Wire.Machine

variable {σ α : Type} {m : Machine σ α} {s : σ} {c d : Cursor σ} {xs : Bytes}
  {ts : List α}

def Invariant (m : Machine σ α) (P : σ → Prop) :=
  ∀ {s a front}, P s → m.takes s a front → P a.next

theorem Invariant.drain {P : σ → Prop} (stable : m.Invariant P)
    (s : σ) (bs : Bits) (ok : P s) : P (m.drain s bs).state := by
  cases hit : m.read s bs with
  | none => rw [no_read hit];exact ok
  | some r =>
    obtain ⟨a,tail⟩ := r
    obtain ⟨head,valid,eq⟩ := (m.exact s ..).mp hit
    rw [one hit]
    exact stable.drain a.next tail (stable ok valid)
termination_by bs.length
decreasing_by apply shrink;assumption

theorem Invariant.waiting {P : σ → Prop} (stable : m.Invariant P) (ok : P c.state)
    (hit : m.reference c xs = .more ts d) : P d.state := by
  rw [reference,finish] at hit
  split at hit
  · contradiction
  split at hit
  · cases hit;exact stable.drain _ _ ok
  · contradiction

end RCompress.Wire.Machine

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

def Sane (rule : Rule) : Mode → Prop
  | .plain _ n => n < 65535
  | .lengths _ s => s.Fits rule ∧ 0 < s.left
  | .codes _ c => c = fixed ∨ ∃ b : Books, c = dynamic b ∧
      b.literals.length ≤ 286 ∧ b.distances.length ≤ 32 ∧ Legal rule b.literals b.distances
  | _ => True

def Bounded (rule : Rule) (s : Control) := s.phase < 8 ∧ Sane rule s.mode

variable {rule : Rule} {pos : Nat} {s t : Mode} {last : Bool} {p : Growth}
  {bs : Bits} {a : Action Mode Token}

theorem finish_ok (rule : Rule) (last : Bool) : Sane rule (finish last) := by
  cases last <;> trivial

theorem raw_ok (rule : Rule) (last : Bool) {n : Nat} (low : n ≤ 65535) :
    Sane rule (bytes last n) := by
  cases n with
  | zero => exact finish_ok ..
  | succ n => exact low

theorem entered {e : Entry} (h : Begins pos e bs) (rule : Rule) : Sane rule (opened e) := by
  cases h with
  | plain _ _ _ eq => exact raw_ok _ _ (by omega)
  | fixed => exact .inl rfl
  | counts => trivial

theorem after_ok (valid : p.Fits rule) (eq : after rule last p = some t) : Sane rule t := by
  rw [after] at eq
  split at eq
  next done =>
    obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
    have size := valid.size
    have width : p.rev.reverse.length = p.info.literals + p.info.distances := by
      rw [List.length_reverse];omega
    obtain ⟨l,d,_,legal⟩ := (make_iff width).mp hit
    have := valid.valid
    unfold Metadata.valid at this
    exact .inr ⟨b,rfl,by omega,by omega,legal⟩
  next more =>
    cases eq
    exact ⟨valid,by omega⟩

theorem step_ok (ok : Sane rule s) (step : Takes rule pos s a bs) :
    Sane rule a.next := by
  cases s with
  | endOfStream => exact False.elim step
  | entry =>
    obtain ⟨e,h,eq⟩ := step;cases eq;exact entered h rule
  | plain last n =>
    obtain ⟨_,_,eq⟩ := step;cases eq
    exact raw_ok rule last (Nat.le_of_lt ok)
  | fields =>
    obtain ⟨m,h,eq⟩ := step;cases eq;exact Growth.initial h.1
  | lengths =>
    obtain ⟨r,_,hit⟩ := step
    obtain ⟨le,_,keep⟩ := progress.mp hit
    exact after_ok (Growth.bounded_add ok.1 le) keep
  | codes last c =>
    obtain ⟨u,_,eq⟩ := step;cases eq
    cases u with
    | none => exact finish_ok ..
    | some => exact ok

theorem bounded (rule : Rule) : (parser rule).Invariant (Bounded rule) := by
  intro s a front ok hit
  obtain ⟨u,valid,rfl⟩ := hit
  exact ⟨Nat.mod_lt _ (by decide),step_ok ok.2 valid⟩

theorem bounded_start (rule : Rule) : Bounded rule initial.state := ⟨by decide,by trivial⟩

end RCompress.Deflate.Live
