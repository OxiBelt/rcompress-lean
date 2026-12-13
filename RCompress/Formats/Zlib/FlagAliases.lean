import RCompress.Formats.Zlib.FoldedFlags

namespace RCompress.Zlib.Opening.Direct

def checkField (exp hint check : Nat) := (4*exp+2+hint+check)%31 = 0

theorem split_field (e : Fin 8) (b : UInt8) :
    accepts e b ↔ checkField e.val (b.toNat/32) (b.toNat%32) := by
  rw [← folded_exact]
  have := small b
  have := e.isLt
  simp only [folded,checkField,key,residue,Bool.or_eq_true,beq_iff_eq]
  unfold key at *
  omega

/-- hint combines FLEVEL with FDICT. Multiple encodings must be
    accepted for these two control combinations. -/
theorem aliases (e hint : Fin 8) (a b : Fin 32) :
    a.val < b.val ∧ checkField e.val hint.val a.val ∧ checkField e.val hint.val b.val ↔
      a.val = 0 ∧ b.val = 31 ∧
      ((e.val = 6 ∧ hint.val = 5) ∨ (e.val = 7 ∧ hint.val = 1)) := by
  have := e.isLt
  have := hint.isLt
  have := a.isLt
  have := b.isLt
  have cases (v : Nat) (pos : 0 < v) (hi : v ≤ 68) :
      v%31 = 0 ↔ v = 31 ∨ v = 62 := by omega
  unfold checkField
  rw [cases _ (by omega) (by omega),cases _ (by omega) (by omega)]
  omega

def flags := (List.range 256).filter fun b => inverse (b%32 + b/32) < 8

theorem all_flags (b : UInt8) :
    b.toNat ∈ flags ↔ ∃ e : Fin 8, accepts e b := by
  rw [flags,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨_,h.2⟩,(answer _ b).mp rfl⟩
  · rintro ⟨e,ok⟩
    have eq := (answer _ _).mpr ok
    unfold key at eq
    exact ⟨b.toNat_lt,by rw [eq];exact e.isLt⟩

theorem count : flags.length = 66 ∧
    (flags.filter (fun b => b/32%2 == 1)).length = 34 := by decide +kernel

def packedBytes :=
  ((List.range 20).map fun i => UInt8.ofNat (inverse (2*i) + 16*inverse (2*i+1))).toArray

def lookup (k : Nat) :=
  let both := (packedBytes[k/2]?.getD 0).toNat
  if k%2 = 0 then both%16 else both/16

theorem space : packedBytes.size = 20 := by simp [packedBytes]

theorem all_keys : (List.range 39).all (fun k => lookup k == inverse k) = true :=
  by decide +kernel

theorem lookup_eq (b : UInt8) : lookup (key b) = inverse (key b) := by
  have hit := List.all_eq_true.mp all_keys _ (List.mem_range.mpr (small b))
  exact of_decide_eq_true hit

def compactFlag (id : Option Bytes) (e : Fin 8) (b : UInt8) :=
  if lookup (key b) = e.val then enter id ⟨e,decide (b.toNat/32%2 = 1)⟩ else .reject

theorem compact_eq (id : Option Bytes) (e : Fin 8) (b : UInt8) :
    compactFlag id e b = checkFlag id e b := by
  rw [← flag_eq .split,compactFlag,lookup_eq]
  rw [testFlag]
  by_cases h : accepts e b
  · rw [ite_eq_left ((answer _ _).mpr h),ite_eq_left ((test_ok _ _ _).mpr h)]
  · rw [ite_eq_right (mt (answer _ _).mp h),ite_eq_right (mt (test_ok _ _ _).mp h)]

end RCompress.Zlib.Opening.Direct
