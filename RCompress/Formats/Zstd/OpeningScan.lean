import RCompress.Formats.Zstd.HeaderScan

namespace RCompress.Zstd.Incremental
open Wire

def Skippable (n : Nat) := 0x184d2a50 ≤ n ∧ n ≤ 0x184d2a5f

instance (n : Nat) : Decidable (Skippable n) := by unfold Skippable;infer_instance

abbrev Start := Scanner.Both Octets Nat (AfterMagic ⊕ Skip.State)

def after (n : Nat) : Scanner (AfterMagic ⊕ Skip.State) (Option Header) :=
  if n = marker then (afterMagic.filterMap (fun h => some (some h))).onLeft
  else if Skippable n then (Skip.machine.filterMap (fun _ => some none)).onRight
  else Scanner.stop none

def opening : Scanner Start (Option Header) := (number 4).bind after

theorem active : ∃ t, opening.start = .need t := ⟨_,rfl⟩

variable {xs rest : Bytes} {h : Header}

theorem standard : opening.read xs = some (some h,rest) ↔ readHeader xs = some (h,rest) := by
  rw [opening,Scanner.bind_iff,number_eq (by decide),header,Option.bind_eq_some_iff]
  simp only [Prod.exists]
  apply exists_congr
  intro n
  apply exists_congr
  intro r
  by_cases yes : n = marker
  · simp [after,yes,Scanner.filter_iff]
  rw [after,ite_eq_right yes,ite_eq_right yes]
  split <;> simp [Scanner.filter_iff,Scanner.read_stop]

theorem discard : opening.read xs = some (none,rest) ↔
    ∃ n payload pre, FrameSpec (.skip n payload) pre ∧ xs = pre++rest := by
  rw [opening,Scanner.bind_iff,number_eq (by decide)]
  constructor
  · rintro ⟨n,r,head,tail⟩
    obtain ⟨fit,rfl⟩ := readLittle_iff.mp head
    rw [after] at tail
    split at tail
    · simp [Scanner.filter_iff] at tail
    next =>
      split at tail
      next good =>
        rw [Scanner.right_eq,Scanner.filter_iff] at tail
        obtain ⟨⟨⟩,skip,_⟩ := tail
        rw [Skip.exact,Skip.read] at skip
        obtain ⟨⟨size,body⟩,len,read⟩ := Option.bind_eq_some_iff.mp skip
        obtain ⟨lim,rfl⟩ := readLittle_iff.mp len
        obtain ⟨payload,rfl,rfl⟩ := Skip.drop_iff.mp read
        exact ⟨_,_,_,.skip good.1 good.2 (leField_iff.mpr ⟨fit,rfl⟩)
          (leField_iff.mpr ⟨lim,rfl⟩),by simp⟩
      next => simp [Scanner.read_stop] at tail
  · rintro ⟨n,payload,pre,frame,rfl⟩
    cases frame with
    | skip lo hi tag len =>
      obtain ⟨fit,rfl⟩ := leField_iff.mp tag
      obtain ⟨lim,rfl⟩ := leField_iff.mp len
      have no : n ≠ marker := by unfold marker;omega
      simp only [List.append_assoc]
      refine ⟨_,_,readLittle_emit fit _,?_⟩
      rw [after,ite_eq_right no,ite_eq_left (show Skippable n from ⟨lo,hi⟩),
        Scanner.right_eq,Scanner.filter_iff,Skip.exact,Skip.read,readLittle_emit lim]
      exact ⟨(),Skip.drop_iff.mpr ⟨_,rfl,rfl⟩,rfl⟩

end RCompress.Zstd.Incremental
