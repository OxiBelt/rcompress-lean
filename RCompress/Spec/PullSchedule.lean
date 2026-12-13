import RCompress.Algorithms.PhasePull

namespace RCompress.Brotli.Rolling.Source
open LZ

def deliver (s : Source) (off : Nat) : List Nat → Bytes × Nat
  | [] => ([],off)
  | q::qs =>
    let now := s.read off q
    let tail := s.deliver now.2 qs
    (now.1.toList ++ tail.1,tail.2)

theorem prefixEq (s : Source) (off : Nat) (ok : off ≤ s.size) (qs : List Nat) :
    s.deliver off qs = ((s.bytes.drop off).take qs.sum,min s.size (off+qs.sum)) := by
  induction qs generalizing off with
  | nil => simp [deliver,Nat.min_eq_right ok]
  | cons q qs ih =>
    obtain ⟨out,len,pos,fit⟩ := bounded s off q ok
    have next : s.bytes.drop (s.read off q).2 = (s.bytes.drop off).drop q := by
      rw [List.drop_drop,pos,len]
      by_cases room : q ≤ s.size-off
      · rw [Nat.min_eq_left room]
      · rw [List.drop_eq_nil_of_le (by rw [exactSize];omega),
          List.drop_eq_nil_of_le (by rw [exactSize];omega)]
    rw [deliver]
    rw [ih _ fit,out]
    simp only [List.sum_cons,List.take_add,next,Prod.mk.injEq,true_and]
    omega

theorem complete (s : Source) (qs : List Nat) (enough : s.size ≤ qs.sum) :
    s.deliver 0 qs = (s.bytes,s.size) := by
  rw [prefixEq _ _ (Nat.zero_le _),List.drop_zero,List.take_of_length_le
    (by rw [exactSize];exact enough),Nat.zero_add,Nat.min_eq_left enough]

/-- The chunks in a delivery plan may be SIMD waves, including an
    underfilled last wave. Individual lanes have no mutual dependency. -/
def waves (a : Snapshot) (off width n : Nat) :=
  (cycle a (off+n)).deliver off (schedule width n)

theorem waveEq (a : Snapshot) (off width n : Nat) :
    waves a off width n = (a.read off n,off+n) := by
  have enough : off+n ≤ (cycle a (off+n)).size := Nat.le_refl _
  rw [waves,prefixEq _ _ (by simp [size]),schedule_sum,← portion _ _ _ enough]
  simp [size,slice]

end RCompress.Brotli.Rolling.Source
