import RCompress.Formats.Shared.Search.Share.SharedSavings

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

/-- Logical byte strings in resident projection keys. The hash slots,
    offsets and any rank directories are deliberately accounted separately. -/
def storedBytes (b : Bank) (n : Nat) (sel : Selection) (js : List Job) :=
  ((families js).map fun f => footprint (shared b n f sel (members js f))).sum

theorem kept (b : Bank) (n : Nat) (sel : Selection) (js : List Job) :
    storedBytes b n sel js = reserved n sel js (fun f => footprint (b.compile f)) :=
  allocation b n sel js footprint (by simp [footprint])

theorem footprintBound {b : Bank} {n : Nat} (uniform : b.Uniform n)
    (sel : Selection) (js : List Job) :
    storedBytes b n sel js ≤ b.size*n*(families js).length := by
  rw [kept,reserved]
  generalize families js = fs
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    have limit := (payload uniform f).2
    rw [onceFee];split <;> omega

theorem saving (b : Bank) (n : Nat) (sel : Selection) (js : List Job) :
    baseline n sel js (fun f => footprint (b.compile f)) =
      storedBytes b n sel js + saved n sel js (fun f => footprint (b.compile f)) := by
  rw [kept,amortize]

theorem entries (b : Bank) (n : Nat) (sel : Selection) (js : List Job) :
    ((families js).map (fun f => (shared b n f sel (members js f)).size)).sum ≤
      b.size*(families js).length := by
  rw [allocation b n sel js (fun a => a.size) (by simp)]
  exact cells ..

end RCompress.Shared.Search.Share
