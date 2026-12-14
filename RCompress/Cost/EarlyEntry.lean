import RCompress.Formats.Container.PriceHint
import RCompress.Experiments.EntryMaximum
import RCompress.Algorithms.EntryDebit

namespace RCompress.Container.Access

theorem charged_extent {s : Region} {amount n : Nat}
    (ok : quoteEntry s = some (amount,n)) :
    5 ≤ n ∧ n ≤ 617 ∧ n ≤ s.count := by
  obtain ⟨⟨⟨_,_⟩,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at done
  split at done
  next valid => cases done;exact valid.2
  next => contradiction

theorem budget (s : Region) : (s.sample 38).length ≤ 38 := by
  rw [Region.sample_eq,List.length_take];omega

theorem agreement {s : Region} {r : Row} {d w : Nat} (ok : next w s = some (r,d)) :
    quoteEntry s = some (r.charge,d) := quote_ok (next_iff.mp ok)

theorem unchecked :
    ∃ s, quoteEntry s = some (0,5) ∧ wide s = none := by
  exact ⟨Region.entire #[5,3,2,0,0],by decide +kernel⟩

theorem max_entry :
    quoteEntry (Region.entire (Extreme.wire 9 Extreme.full).toArray) =
      some (2^62,617) := by
  decide +kernel

end RCompress.Container.Access
