import RCompress.Formats.Deflate.Learned.LearnedRepeatFees

namespace RCompress.Deflate.Learned.Census
open LZ Wave Wave.Joint

def table (b : Model) (ts : List Token) :=
  ((groups ts).map (amount b)).toArray

def cached (b : Model) (ts : List Token) : Token → Nat :=
  let keys := groups ts
  let fees := table b ts
  fun t => fees[keys.idxOf (field t)]?.getD 0

theorem entries (b : Model) (ts : List Token) : (table b ts).size = (groups ts).length := by
  simp [table]

theorem hit (b : Model) {t : Token} {ts : List Token} (seen : t ∈ ts) :
    cached b ts t = amount b (field t) := by
  have present : field t ∈ groups ts := group_iff.mpr ⟨t,seen,rfl⟩
  have lt := List.idxOf_lt_length_iff.mpr present
  simp only [cached,table,List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem lt,
    List.getElem_idxOf lt,Option.map_some,Option.getD_some]

theorem materialize (b : Model) (k : Quote.Layout) (w cap i : Nat)
    (fetch : Lookup Unit Unit) {ts : List Token}
    (legal : ∀ t ∈ ts, permitted fixedLL fixedD (some t)) :
    ts.flatMap (Quote.offer (cached b ts) w cap i fetch) =
      ts.flatMap (Quote.offer (Quote.reader b k) w cap i fetch) := by
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t seen
  rw [Quote.offer,Quote.offer,hit b seen,exact_amount b k (legal t seen)]

theorem lower (ts : List Token) (other : List Field)
    (rep : ∀ t ∈ ts, field t ∈ other) : (groups ts).length ≤ other.length := by
  apply (compact ts).1.length_le_of_subset
  intro k seen
  obtain ⟨t,member,rfl⟩ := group_iff.mp seen
  exact rep _ member

end RCompress.Deflate.Learned.Census
