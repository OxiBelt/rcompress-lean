import RCompress.Formats.Deflate.DRangeModel

namespace RCompress.Deflate.Describe.Pulse
open Joint

def extent (w : Nat) (xs : List Nat) :=
  let group := Joint.group (batches xs) w
  (group.map Batch.size).sum + group.length

/-- Each maximal run after the first needs a separator. -/
theorem reserved (w : Nat) (xs : List Nat) :
    extent w xs ≤ xs.length + if xs.head? = some w then 1 else 0 := by
  cases xs with
  | nil => simp [extent,group,batches]
  | cons u ys =>
    let tail := ys.drop (span u ys)
    obtain ⟨parts,diff⟩ := after u ys
    have size : ys.length = span u ys + tail.length := by
      have h := congrArg List.length parts
      simpa [tail] using h
    have fewer : tail.length < (u::ys).length := by simp;omega
    have ih := reserved w tail
    simp only [extent] at ih ⊢
    rw [batches]
    simp only [group,List.filter_cons,List.head?_cons,Option.some.injEq,List.length_cons] at ih ⊢
    by_cases same : u = w
    · subst u
      rw [ite_eq_right diff] at ih
      simp only [beq_self_eq_true,↓reduceIte,List.map_cons,List.sum_cons,Batch.size,List.length_cons]
      unfold tail at ih size
      omega
    · simp only [beq_eq_false_iff_ne.mpr same,ite_eq_right same,Bool.false_eq_true,↓reduceIte]
      unfold tail at ih size
      split at ih <;> omega
termination_by xs.length

theorem capped (w : Nat) (xs : List Nat) :
    Bank.Domain true (xs.length+1) (stats (batches xs) w) := by
  have h := reserved w xs
  simp only [extent] at h
  unfold stats
  obtain ⟨ok,sum,le⟩ := Bank.built (group (batches xs) w)
  refine ⟨ok,?_⟩
  simp only [Bank.charge,sum,↓reduceIte]
  split at h <;> omega

theorem physical_fit {b : Dynamic.Books} (cnt : Dynamic.CountsOK b) (w : Nat) :
    Bank.Domain true 319 (stats (batches (input b)) w) := by
  have cap := total_widths cnt
  have ok := capped w (input b)
  exact ⟨ok.1,Nat.le_trans ok.2 (by omega)⟩

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse.Bank

def directory (n : Nat) := Weighted.prepare (prices true) n

def encode (table : Weighted.Cache) (n : Nat) (x : Bank) :=
  Weighted.lookup table (prices true) 0 x.coords - n/6

def decode (table : Weighted.Cache) (n i : Nat) :=
  lift (Weighted.restore table (prices true) 0 n (shift n i))

def narrow (x : Bank) := encode (directory 319) 319 x

def widen (i : Nat) := decode (directory 319) 319 i

theorem encode_eq {x : Bank} {n : Nat} (ok : Domain true n x) :
    encode (directory n) n x = key true n x := by
  have eq := Weighted.correct (Nat.le_refl n) (forward ok)
  rw [Nat.sub_self] at eq
  rw [encode,directory,eq,key]

theorem decode_eq {n i : Nat} (small : i < space true n) :
    decode (directory n) n i = unpackKey true n i := by
  have cap : shift n i < Weighted.count (prices true) n := by
    unfold space at small;unfold shift;split <;> omega
  have eq := Weighted.restore_eq _ n n _ (Nat.le_refl n) cap
  rw [Nat.sub_self] at eq
  rw [decode,directory,eq,unpackKey]

theorem compact {n : Nat} {x : Bank} (ok : Domain true n x) :
    encode (directory n) n x < space true n ∧
    decode (directory n) n (encode (directory n) n x) = x := by
  rw [encode_eq ok,decode_eq (range ok),inverse ok]
  exact ⟨range ok,rfl⟩

theorem number : space true 319 = 943071714 := by decide +kernel

theorem narrow_correct {x : Bank} (ok : Domain true 319 x) :
    narrow x < 943071714 ∧ widen (narrow x) = x := by
  rw [← number]
  exact compact ok

end RCompress.Deflate.Describe.Pulse.Bank

namespace RCompress.Deflate.Describe.Pulse
open Joint

def packed (bs : List Batch) (w : Nat) := (stats bs w).narrow

theorem packed_span {xs : List Nat} (le : xs.length ≤ 318) (w : Nat) :
    packed (batches xs) w < 2^30 ∧
    Bank.widen (packed (batches xs) w) = stats (batches xs) w := by
  have ok := capped w xs
  have fits : Bank.Domain true 319 (stats (batches xs) w) :=
    ⟨ok.1,Nat.le_trans ok.2 (by omega)⟩
  obtain ⟨small,e⟩ := Bank.narrow_correct fits
  exact ⟨Nat.lt_trans small (by decide),e⟩

variable {a b : Dynamic.Books} {w : Nat}

def index (cnt : Dynamic.CountsOK b) (w : Nat) : Fin (2^30) :=
  ⟨_,(packed_span (total_widths cnt) w).1⟩

theorem decode_index (cnt : Dynamic.CountsOK b) (w : Nat) :
    Bank.widen (index cnt w).val = stats (batches (input b)) w :=
  (packed_span (total_widths cnt) w).2

theorem bank_eq (left : Dynamic.CountsOK a) (right : Dynamic.CountsOK b) (w : Nat) :
    packed (batches (input a)) w = packed (batches (input b)) w ↔
    stats (batches (input a)) w = stats (batches (input b)) w := by
  constructor
  · intro eq
    rw [← decode_index left w,← decode_index right w]
    exact congrArg Bank.widen eq
  · intro eq;exact congrArg Bank.narrow eq

theorem exact_price (left : Dynamic.CountsOK a) (right : Dynamic.CountsOK b)
    (pos : 0 < w) (hi : w < 16) :
    index left w = index right w ↔ ∀ p,
      total p (group (batches (input a)) w) = total p (group (batches (input b)) w) :=
  Fin.ext_iff.trans ((bank_eq left right w).trans (all pos hi))

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse

def binary (n i : Nat) := (List.range n).map fun j => if i.testBit j then 9 else 0

def edge (k : Nat) := ((List.replicate k [9,9,9,9,0]).flatten ++ [9,9,9,9,9,9,9,9])

theorem tight :
    (edge 62).length = 318 ∧
    (stats (batches (edge 62)) 9).charge true = 319 := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse
