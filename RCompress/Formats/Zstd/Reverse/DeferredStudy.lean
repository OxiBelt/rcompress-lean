import RCompress.Formats.Zstd.Reverse.DeferredAdmission

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint

/-- Scalar count of the tag tests the reverse constraint solver would
    perform if it processed one state at each position of a fixed path. -/
def tests (ts : List Token) := ((ts.map Search.codes).map List.length).sum

theorem one (q : Search.Query) (t : Token) (s : State) :
    ((machine q).tariff.offers t s).length = 1 := rfl

theorem tagged (q : Search.Query) (t : Token) (s : Search.State) :
    (q.engine.offers t s).length ≤ (Search.codes t).length := by
  unfold Search.Query.engine Search.tariff Search.offers
  dsimp only
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map ..))

theorem estimate (ts : List Token) :
    tests ts = ts.length + 3*Joined.count ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [tests,List.map_cons,List.sum_cons,List.length_cons,Joined.count,
      Search.codes,List.length_nil] at * <;> omega

theorem longer (ts : List Token) :
    tests ts = ((ts.map fun _ => 1).sum) + 3*Joined.count ts := by
  rw [estimate]
  have count : (ts.map fun _ => 1).sum = ts.length := by
    induction ts with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
  rw [count]

end RCompress.Zstd.Backward.Deferred
