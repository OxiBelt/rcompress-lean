import RCompress.Formats.Brotli.Snapshots.Order.SummaryEnvelope

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

/-- Calls saved relative to two logical support reads per query. -/
def single (m u : Nat) :=
  if u = 2^u.log2 then m/u+1 else 0

def discounts (m : Nat) := ((upto m).map (single m)).sum

def powers (m k : Nat) := ((List.range k).map fun d => m/2^d+1).sum

def term (m u d : Nat) := if u = 2^d then m/2^d+1 else 0

theorem small {m d : Nat} : d < Narrow.space m ↔ 2^d ≤ m := by
  have h := Narrow.space_iff (n := m) (w := d)
  omega

theorem unitTerm {m u : Nat} (ok : u ∈ upto m) :
    single m u = ((List.range (Narrow.space m)).map (term m u)).sum := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ok
  have le := List.mem_range.mp hi
  rw [single]
  split
  next hit =>
    have idx : (i+1).log2 < Narrow.space m := small.mpr (by rw [←hit];omega)
    have eq (d : Nat) : i+1 = 2^d ↔ d = (i+1).log2 :=
      ⟨fun h => by rw [h,Nat.log2_two_pow],fun h => by rw [h];exact hit⟩
    unfold term
    simp only [eq]
    rw [isolated (Narrow.space m) (i+1).log2 (fun d => m/2^d+1),ite_eq_left idx,←hit]
  next miss =>
    have no (d : Nat) : i+1 ≠ 2^d := by
      intro h;apply miss;rw [h,Nat.log2_two_pow]
    unfold term
    simp [no,List.map_const',List.sum_replicate_nat]

theorem exponentTerm {m d : Nat} (ok : d ∈ List.range (Narrow.space m)) :
    ((upto m).map (fun u => term m u d)).sum = m/2^d+1 := by
  have bound := small.mp (List.mem_range.mp ok)
  have pos := Nat.two_pow_pos d
  have eq (i : Nat) : i+1 = 2^d ↔ i = 2^d-1 := by omega
  simp only [upto,List.map_map,Function.comp_def,term,eq]
  rw [isolated m (2^d-1) (fun _ => m/2^d+1),ite_eq_left (by omega : 2^d-1 < m)]

theorem singleSum (m : Nat) : discounts m = powers m (Narrow.space m) := by
  have into := List.map_congr_left (l := upto m) (f := single m)
    (g := fun u => ((List.range (Narrow.space m)).map (term m u)).sum)
    (fun _ h => unitTerm h)
  rw [discounts,into,sum_swap (upto m) _ (term m)]
  exact congrArg (List.sum (α := Nat)) (List.map_congr_left (fun _ h => exponentTerm h))

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
