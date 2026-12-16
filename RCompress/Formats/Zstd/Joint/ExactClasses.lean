import RCompress.Formats.Zstd.Joint.ExactKeys

namespace RCompress.Zstd.Joined.Stored.Kind

def top (k : Kind) (h : Nat) := min h (if k = .raw then k.shape.stop else k.shape.stop-1)

def classes (k : Kind) (h : Nat) : List (Option Nat) :=
  let regular := (List.range (k.top h + 1)).map some
  if k.exceptional h then none :: regular else regular

variable {k : Kind} {h x j : Nat}

theorem inRange (hit : k.code h x = some j) : j ≤ k.top h := by
  have pos := gap k
  have high : 2 ≤ k.shape.stop := by omega
  have len := limited hit
  unfold top
  unfold code at hit
  split at hit
  next yes =>
    rw [ite_eq_right yes.2]
    split at hit
    · contradiction
    · cases hit;omega
  next no =>
    cases hit
    have := Pair.small k.shape h x
    by_cases a : k = .raw
    · rw [ite_eq_left a];omega
    have nz : 0 < x := Nat.pos_of_ne_zero (fun eq => no ⟨eq,a⟩)
    rw [ite_eq_right a]
    omega

def witness (k : Kind) : Option Nat → Nat
  | none => 0
  | some t => k.shape.stop - t

theorem regular (within : j ≤ k.top h) :
    k.code h (k.witness (some j)) = some j := by
  rw [witness,code]
  unfold top at within
  have le : j ≤ min h k.shape.stop := by split at within <;> omega
  have pos := gap k
  have ok : ¬ (k.shape.stop - j = 0 ∧ k ≠ .raw) := by
    rintro ⟨zero,other⟩
    rw [ite_eq_right other] at within
    omega
  rw [ite_eq_right ok,Pair.representative k.shape le]

theorem opened (live : k.exceptional h) : k.code h (k.witness none) = none := by
  have n : k ≠ .raw := by intro eq;subst k;contradiction
  simp [code,witness,n,live]

theorem members (k : Kind) (h : Nat) :
    none ∈ k.classes h ↔ k.exceptional h := by
  rw [classes]
  split <;> simp [*]

theorem ordinary (k : Kind) (h j : Nat) :
    some j ∈ k.classes h ↔ j ≤ k.top h := by
  rw [classes]
  split <;> simp [Nat.lt_succ_iff]

theorem contains (k : Kind) (h x : Nat) : k.code h x ∈ k.classes h := by
  cases hit : k.code h x with
  | none => exact (members ..).mpr (special hit).2
  | some j => exact (ordinary ..).mpr (inRange hit)

theorem recover {a : Option Nat} (mem : a ∈ k.classes h) : k.code h (k.witness a) = a := by
  cases a with
  | none => exact opened ((members ..).mp mem)
  | some j => exact regular ((ordinary ..).mp mem)

theorem unique (k : Kind) (h : Nat) : (k.classes h).Nodup := by
  have ok := List.nodup_range (n := k.top h+1)
  have distinct : ((List.range (k.top h+1)).map some).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp ok).imp fun ne eq => ne (Option.some.inj eq)))
  rw [classes]
  split
  · exact List.nodup_cons.mpr ⟨by simp,distinct⟩
  · exact distinct

theorem sizes (h : Nat) :
    (raw.classes h).length = 1 + min h 4096 ∧
    (constant.classes h).length = 1 + min h 4095 + (if 32 ≤ h then 1 else 0) ∧
    (sequences.classes h).length = 1 + min h 32511 + (if 0 < h then 1 else 0) := by
  by_cases long : 32 ≤ h
  · simp [classes,top,exceptional,shape,long,show 0 < h by omega,Nat.add_comm]
  by_cases pos : 0 < h <;> simp [classes,top,exceptional,shape,long,pos,Nat.add_comm]

/-- Any exact split into a past and a residual fee must separate
    the enumerated representatives, regardless of its state type. -/
theorem irreducible {σ : Type} {state : Nat → σ} {paid : Nat → Nat}
    {evaluate : σ → Nat → Nat} (ok : ∀ n p, p ≤ h →
      paid n + evaluate (state n) p = k.meter.pay (n+p))
    {a b : Option Nat} (one : a ∈ k.classes h) (two : b ∈ k.classes h)
    (shared : state (k.witness a) = state (k.witness b)) : a = b := by
  have same : k.meter.Same (k.witness a) (k.witness b) h := by
    intro p le
    rw [Meter.change,Meter.change,← ok _ _ le,← ok _ _ le,← ok _ _ (Nat.zero_le h),
      ← ok _ _ (Nat.zero_le h),shared]
    omega
  have eq := (k.classify ..).mp same
  rwa [recover one,recover two] at eq

end RCompress.Zstd.Joined.Stored.Kind
