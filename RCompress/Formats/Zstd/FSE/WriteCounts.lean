import RCompress.Formats.Zstd.FSE.Counts

namespace RCompress.Zstd.FSE
open Wire

/-- The description ends exactly at exhaustion. Trailing zero entries
    cannot be signalled and belong to the implicit unused alphabet. -/
def Fits : Nat → Distribution → Prop
  | n, [] => n = 0
  | n, p :: ps => 0 < n ∧ -1 ≤ p ∧ p.natAbs ≤ n ∧ Fits (n-p.natAbs) ps

def peel : Distribution → Nat × Distribution
  | [] => (0, [])
  | p :: ps =>
    if p = 0 then
      let r := peel ps
      (r.1+1, r.2)
    else (0,p :: ps)

theorem peel_spec (ps : Distribution) :
    List.replicate (peel ps).1 0 ++ (peel ps).2 = ps ∧
    (peel ps).2.length ≤ ps.length := by
  induction ps with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons p ps ih =>
    by_cases e : p = 0
    · subst p
      simp only [peel, ↓reduceIte, List.replicate_succ, List.cons_append,
        ih.1, List.length_cons]
      exact ⟨True.intro,Nat.le_succ_of_le ih.2⟩
    · simp [peel,e]

theorem peel_zero {n : Nat} {ps : Distribution} (ok : Fits n ps) : Fits n (peel ps).2 := by
  induction ps with
  | nil => exact ok
  | cons p ps ih =>
    by_cases e : p = 0
    · subst p
      simp only [peel,↓reduceIte]
      exact ih (by simpa using (show Fits (n-(0:Int).natAbs) ps from (Fits.eq_2 .. ▸ ok).2.2.2))
    · simpa [peel,e] using ok

theorem extend_zero {n : Nat} {ps : Distribution} (pos : 0 < n) (ok : Fits n ps) (k : Nat) :
    Fits n (List.replicate k 0 ++ ps) := by
  induction k with
  | zero => exact ok
  | succ k ih => simp [List.replicate_succ,Fits,pos,ih]

theorem Counts.fits {n : Nat} {ps : Distribution} {bs : Bits} (ok : Counts n ps bs) :
    Fits n ps := by
  induction ok with
  | done => rfl
  | nonzero pos ne bound _ ih =>
    rw [Fits]
    exact ⟨pos,by simp [frequency]; omega,(frequency_bound _ _ pos bound.1 ne).2,ih⟩
  | skip pos _ _ _ ih => exact extend_zero pos ih _

def putCounts (n : Nat) (ps : Distribution) : Bits :=
  match ps with
  | [] => []
  | p :: tail =>
    if p = 0 then
      let z := peel tail
      putBound (n+1) 1 ++ zeros z.1 ++ putCounts n z.2
    else
      putBound (n+1) (p+1).toNat ++ putCounts (n-p.natAbs) tail
termination_by ps.length
decreasing_by
  · simp only [List.length_cons]
    exact Nat.lt_succ_of_le (peel_spec _).2
  · simp

theorem putCounts_spec {n : Nat} {ps : Distribution} (ok : Fits n ps) :
    Counts n ps (putCounts n ps) := by
  rw [putCounts.eq_def]
  cases ps with
  | nil =>
    have e : n = 0 := ok
    subst n
    exact .done
  | cons p ps =>
    rw [Fits] at ok
    obtain ⟨pos,lo,hi,tail⟩ := ok
    simp only
    split
    next e =>
      subst p
      simp only [Int.natAbs_zero,Nat.sub_zero] at tail
      have next := putCounts_spec (peel_zero tail)
      have combined := Counts.skip pos
        ((bounded_encoding (Nat.zero_lt_succ _)).mpr ⟨by omega,rfl⟩)
        (zeros_spec (peel ps).1) next
      rwa [List.replicate_succ,List.cons_append,(peel_spec ps).1] at combined
    next e =>
      have eq : frequency (p+1).toNat = p := by simp [frequency]; omega
      have val : (p+1).toNat ≤ n+1 := by omega
      have sub := putCounts_spec tail
      have head := (bounded_encoding (m := n+1) (by omega)).mpr
        (And.intro val (Eq.refl (putBound (n+1) (p+1).toNat)))
      have step := Counts.nonzero (b := putCounts (n-p.natAbs) ps) (ps := ps) pos (show (p+1).toNat ≠ 1 by omega) head
      rw [eq] at step
      exact step sub
termination_by ps.length
decreasing_by
  all_goals
    subst_vars
    have := (peel_spec ps).2
    simp only [List.length_cons] at *
    omega

theorem counts_roundtrip {n : Nat} {ps : Distribution} (ok : Fits n ps) (rest : Bits) :
    getCounts ps.length n (putCounts n ps ++ rest) = some (ps,rest) :=
  (putCounts_spec ok).read (Nat.le_refl _) rest

end RCompress.Zstd.FSE
