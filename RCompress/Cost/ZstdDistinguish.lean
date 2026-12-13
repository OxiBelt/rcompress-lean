import RCompress.Cost.ZstdReach

namespace RCompress.Zstd.Context
open LZ

/-- One minimal-length sequence, with direct offset and no literals. -/
def probe (c : Context) (h : Bytes) (d : Nat) :=
  execute c initial h [] 3 [⟨0,d+3,3⟩]

def skip (c : Context) (n d : Nat) := if c.allowed n d then 0 else 1

def observe (c : Context) (h : Bytes) (d : Nat) : Option UInt8 := do
  let index := c.skip h.length d
  let (out,_) ← c.probe h (d+index)
  out[index]?

variable {c : Context} {a b h : Bytes} {n d : Nat}

theorem direct (allow : c.allowed h.length d) (live : 0 < d)
    (present : d ≤ c.dictionary.length+h.length) :
    c.probe h d = some (periodic (c.dictionary++h) d 3,⟨d,1,4⟩) := by
  have cp := periodic_spec (n := 3) live (by rw [List.length_append];exact present :
    d ≤ (c.dictionary ++ h).length)
  have legal : Transition initial 0 (d+3) ⟨d,1,4⟩ := .inl ⟨by omega,rfl⟩
  have step := Executes.next (c := c) (r := initial) (h := h) (q := ⟨0,d+3,3⟩)
    (lits := []) (pool := []) (by simp [sized]) rfl legal allow
    periodic_length (by simpa using cp) (Executes.last _ _ [])
  simp only [List.nil_append,List.append_nil] at step
  exact step.complete (by simp)

theorem choose (pos : 0 < d) (back : d ≤ n) (usable : d ≤ c.reach n) :
    c.skip n d ≤ 1 ∧ c.allowed n (d+c.skip n d) ∧
      d+c.skip n d ≤ c.dictionary.length + n := by
  rw [skip]
  split
  next can => exact ⟨by decide,can,by omega⟩
  next cannot =>
    unfold allowed at *
    unfold reach at usable
    cases eq : c.rule <;> rw [eq] at usable cannot
    · simp only [back,↓reduceIte] at cannot
      dsimp only at usable ⊢
      split at usable
      next needed =>
        have len := List.length_pos_iff.mpr needed.2
        split <;> omega
      next => omega
    · simp [back] at cannot usable;omega

theorem observed (pos : 0 < d) (back : d ≤ h.length) (usable : d ≤ c.reach h.length) :
    c.observe h d = h[h.length-d]? := by
  obtain ⟨small,allow,present⟩ := choose pos back usable
  let i := c.skip h.length d
  have short : i < 3 := by unfold i;omega
  have origin : i < d+i := by omega
  rw [observe,direct allow (by omega) present]
  change (periodic (c.dictionary++h) (d+i) 3)[i]? = _
  rw [periodic_read short,LZ.lane,LZ.origin,Nat.mod_eq_of_lt origin,List.length_append]
  rw [List.getElem?_append_right (by omega),show c.dictionary.length+h.length-(d+i)+i-
    c.dictionary.length = h.length-d by omega,List.getElem?_eq_getElem (by omega)]
  rfl

theorem distinguishes (len : a.length = b.length)
    (same : ∀ d, c.probe a d = c.probe b d) : c.View a b := by
  have eq (d : Nat) (pos : 0 < d) (back : d ≤ a.length) (use : d ≤ c.reach a.length) :
      a[a.length-d]? = b[b.length-d]? := by
    have backB : d ≤ b.length := len ▸ back
    have useB : d ≤ c.reach b.length := len ▸ use
    rw [← observed pos back use,← observed pos backB useB,observe,observe,len,same]
  refine ⟨len,?_⟩
  rw [← len]
  let w := c.reach a.length
  apply List.ext_getElem
  · simp [len]
  · intro i ha hb
    rw [retain_length] at ha
    have dist : i < min w a.length := ha
    have r := eq (min w a.length-i) (by omega) (by omega) (show _ ≤ w by omega)
    have sa := List.getElem?_eq_getElem (show i < (retain w a).length by rwa [retain_length])
    have sb := List.getElem?_eq_getElem hb
    simp only [retain,List.getElem?_drop] at sa sb
    rw [show a.length - (min w a.length-i) = a.length-w+i by omega,
      show b.length - (min w a.length-i) = b.length-w+i by omega] at r
    exact Option.some.inj (sa.symm.trans (r.trans sb))

theorem continuations (len : a.length = b.length) :
    c.View a b ↔ ∀ r pool k qs, execute c r a pool k qs = execute c r b pool k qs := by
  constructor
  · intro same r pool k qs
    apply Option.ext
    rintro ⟨out,t⟩
    rw [execute_iff,execute_iff]
    exact and_congr_left' ⟨same.transfer,same.symm.transfer⟩
  · intro all
    exact distinguishes len (fun d => all ..)

/-- At fixed length and dictionary any summary sufficient for all
    continuations must distinguish the full retained suffix. -/
theorem necessary {σ : Type} (save : Bytes → σ) (read : σ → Nat → Option (Bytes × Repeats))
    (faithful : ∀ h d, read (save h) d = c.probe h d)
    (len : a.length = b.length) (merge : save a = save b) :
    retain (c.reach a.length) a = retain (c.reach b.length) b :=
  (distinguishes (c := c) len (fun d => by rw [← faithful,← faithful,merge])).2

end RCompress.Zstd.Context
