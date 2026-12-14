import RCompress.Formats.Brotli.ResizeCost

namespace RCompress.Brotli.Resize

def options (p : Profile) :=
  [p.original,p.minimum,ordinaryWindow 16,ordinaryWindow 18]

variable {p : Profile} {w : Window} {shared : Bool}

theorem unique {a b : Window} (level : a.bits = b.bits) (mode : a.large = b.large) : a = b := by
  cases a;cases b
  exact Window.mk.injEq .. |>.mpr ⟨level,mode⟩

theorem reference (source : p.original.Valid shared) : p.Allows shared p.original :=
  ⟨source,rfl,rfl⟩

theorem between (source : p.original.Valid shared) (target : p.Allows shared w)
    (different : w ≠ p.original) :
    p.demand ≤ p.original.size ∧ p.minimum.bits ≤ w.bits ∧
    ∀ b : Window, b.Valid shared → b.large = p.original.large →
      p.minimum.bits ≤ b.bits → p.Allows shared b := by
  obtain ⟨legal,mode,eq⟩ := target
  have separate : w.size ≠ p.original.size := by
    intro same
    have hi := (order source legal).mp (Nat.le_of_eq same.symm)
    have lo := (order legal source).mp (Nat.le_of_eq same)
    exact different (unique (Nat.le_antisymm lo hi) mode)
  have cap : p.demand ≤ p.original.size := by omega
  have base : p.minimum.bits = exponent p.demand := by
    rw [Profile.minimum,lower,Nat.min_eq_right cap]
  refine ⟨cap,by rw [base,exponent_iff legal]; omega,?_⟩
  intro b valid sameMode bound
  rw [base,exponent_iff valid] at bound
  exact ⟨valid,sameMode,by omega⟩

theorem minimum_ok (source : p.original.Valid shared) :
    p.Allows shared p.minimum := by
  obtain ⟨good,le⟩ := valid source p.demand
  have low : min p.original.size p.demand ≤ p.minimum.size :=
    (exponent_iff good).mp (Nat.le_refl _)
  have high : p.minimum.size ≤ p.original.size := (order good source).mpr le
  exact ⟨good,rfl,by omega⟩

theorem coverage (source : p.original.Valid shared) (target : p.Allows shared w)
    (bytes : Nat) :
    ∃ u ∈ options p, p.Allows shared u ∧ (bill p bytes u).NoWorse (bill p bytes w) := by
  by_cases eq : w = p.original
  · subst w;exact ⟨_,List.mem_cons_self,reference source,Cost.NoWorse.refl _⟩
  obtain ⟨_,lo,interval⟩ := between source target eq
  have valid := target.1
  have small := minimum_ok source
  have mode : p.minimum.large = w.large := small.2.1.trans target.2.1.symm
  have same (widthEq : p.minimum.wire.length = w.wire.length) :
      ∃ u ∈ options p, p.Allows shared u ∧ (bill p bytes u).NoWorse (bill p bytes w) :=
    ⟨_,by simp [options],small,favorable bytes small.1 valid lo eq
      (Nat.le_of_eq widthEq) (fun _ => widthEq)⟩
  by_cases big : w.large = true
  · exact same (by simp [width,mode,big])
  have regular : w.large = false := Bool.eq_false_iff.mpr big
  have old : p.original.large = false := target.2.1.symm.trans regular
  have normal : p.minimum.large = false := mode.trans regular
  by_cases short : w.bits < 16
  · exact same (by
      simp only [width,normal,regular,Bool.false_eq_true,↓reduceIte]
      repeat' split
      all_goals omega)
  by_cases one : w.bits = 16
  · have id : w = ordinaryWindow 16 := unique one regular
    exact ⟨w,by simp [options,id],target,Cost.NoWorse.refl _⟩
  by_cases high : 18 ≤ w.bits
  · by_cases near : 18 ≤ p.minimum.bits
    · exact same (by
        simp only [width,normal,regular,Bool.false_eq_true,↓reduceIte]
        repeat' split
        all_goals omega)
    have active := interval (ordinaryWindow 18) ⟨by decide,by change 18 ≤ 24; decide⟩
      old.symm (by change p.minimum.bits ≤ 18; omega)
    have hi : (ordinaryWindow 18).wire.length = w.wire.length := by
      simp [width,ordinaryWindow,regular,show w.bits ≠ 16 by omega,Nat.not_lt.mpr high]
    exact ⟨_,by simp [options],active,favorable bytes active.1 valid high eq
      (Nat.le_of_eq hi) (fun _ => hi)⟩
  have just : w.bits = 17 := by omega
  by_cases other : p.minimum.bits = 16
  · have m := (Resize.valid source p.demand).2
    change p.minimum.bits ≤ p.original.bits at m
    have orig : p.original.bits ≠ 17 := by
      intro e
      exact eq (unique (just.trans e.symm) target.2.1)
    refine ⟨p.minimum,by simp [options],small,favorable bytes small.1 valid lo eq ?_ ?_⟩
    · simp [width,other,normal,regular,just]
    · simp only [width,normal,regular,old,just,Bool.false_eq_true,↓reduceIte]
      repeat' split
      all_goals omega
  · exact same (by
      simp only [width,normal,regular,Bool.false_eq_true,↓reduceIte]
      repeat' split
      all_goals omega)

end RCompress.Brotli.Resize
