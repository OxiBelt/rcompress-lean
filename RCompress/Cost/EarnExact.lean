import RCompress.Algorithms.EarnOffer

namespace RCompress.Deflate.Splice.EditBudget
open Wire

variable {p cap : Nat} {orig : Bytes} {xs ps qs : List Piece} {h : Bits}
    {take : Bool} {e : Nat}

def actual (orig : Bytes) (xs ps : List Piece) :=
  (Patch.changed orig (Align.commit (xs++ps))).length

theorem minimum (loc : Patch.Located orig xs h) (valid : Patch.Permitted orig xs cap e ps) :
    needed (Align.endAt 0 xs) cap h ≤ actual orig xs ps := by
  have first := Patch.flagged loc valid.boundary
  have positive : 0 < actual orig xs ps := List.length_pos_iff.mpr (List.ne_nil_of_mem first)
  rw [needed]
  split
  next => exact positive
  next no =>
    by_cases one : actual orig xs ps = 1
    · obtain ⟨_,hit⟩ := (Patch.oneEdit loc).mpr
        ⟨ps,valid.blocks,valid.limit,valid.boundary,one⟩
      rw [keep,hit] at no;contradiction
    omega

theorem length {p : Nat} (aligned : Align.endAt 0 (xs++ps)%8 = 0)
    (eq : Align.endAt 0 xs = p) :
    8*(Align.commit (xs++ps)).length = p+(encode p ps).length := by
  rw [Align.append,eq,Align.endAt] at aligned
  rw [Align.length,start]
  change 8*ceiling (Align.endAt 0 (xs++ps)) = _
  rw [Align.append,eq,Align.endAt,ceiling];omega

theorem bytes (loc : Patch.Located orig xs h) (live : 0 < cap)
    (hit : choice (Align.endAt 0 xs) cap h take = some ps) :
    (Align.commit (xs++ps)).length + (if take then gain (Align.endAt 0 xs) cap h else 0) =
      minBytes (Align.endAt 0 xs) cap + gain (Align.endAt 0 xs) cap h := by
  have valid := Patch.safe loc hit
  have total := length valid.boundary rfl
  have paid := bill live loc.padding hit
  unfold minBytes
  cases take <;> simp at total paid ⊢ <;> omega

theorem first (live : 0 < gain p cap h) : needed p cap h = 1 := by
  rw [gain] at live
  cases status : keep p cap h with
  | none => rw [status] at live;contradiction
  | some => simp [needed,status]

theorem exact (loc : Patch.Located orig xs h) (live : 0 < cap)
    (hit : choice (Align.endAt 0 xs) cap h take = some ps) :
    actual orig xs ps = budget (Align.endAt 0 xs) cap h take := by
  have valid := Patch.safe loc hit
  have limit : actual orig xs ps ≤ budget (Align.endAt 0 xs) cap h take := valid.changes
  have low := minimum loc valid
  have threshold : ∀ m, (useExtra m take).toNat = 0 ∨ (0 < m ∧ take ∧ (useExtra m take).toNat = 1) :=
    by intro m;cases take <;> by_cases p : 0 < m <;> simp [useExtra,p]
  rw [budget] at limit ⊢
  rcases threshold (gain (Align.endAt 0 xs) cap h) with free|⟨large,yes,extra⟩
  · omega
  have req := first large
  by_cases cheap : actual orig xs ps = 1
  · have fit := (Patch.exactCount loc valid.boundary).1.mp cheap
    have permit : Pad.Fits (Align.endAt 0 xs) cap h ps :=
      ⟨valid.blocks,valid.limit,by rw [← Align.append];exact valid.boundary,fit⟩
    obtain ⟨m,step⟩ := (Pad.possible loc.padding).mpr ⟨_,permit⟩
    have le := Pad.optimal loc.padding step permit
    rw [Pad.size] at le
    have gainEq := increase live loc.padding step
    have paid := bill live loc.padding hit
    simp only [yes,↓reduceIte] at paid
    omega
  omega

end RCompress.Deflate.Splice.EditBudget
