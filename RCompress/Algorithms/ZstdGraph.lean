import RCompress.Cost.ZstdBlock

namespace RCompress.Zstd.Estimate
open RCompress.Zstd.Seq LZ Bellman Wire

def littleFees := ((List.range 131).map lengthFee).toArray

def fastLength (n : Nat) :=
  if n < 131 then littleFees[n]?.getD 0 else 237 + 23*(n-3).log2

def LogBand (i : Nat) :=
  let b := matchBands[i]?.getD default
  131 ≤ b.last → mlMax i = 6 ∧ 2^b.width ≤ b.base-3 ∧ b.last-3 < 2^(b.width+1)

instance (i : Nat) : Decidable (LogBand i) := by unfold LogBand;dsimp only;infer_instance

theorem match_prices : (List.range matchBands.length).all (fun i => decide (LogBand i)) = true := by
  decide +kernel

theorem fast_length {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 131072) : fastLength n = lengthFee n := by
  rw [fastLength]
  split
  next small =>
    rw [littleFees,List.getElem?_toArray,List.getElem?_map,List.getElem?_range small];rfl
  next large =>
    obtain ⟨b,found,base,last,_⟩ := Band.locate match_valid lo (by omega)
    have mem := List.mem_range.mpr (Band.find_lt match_valid lo (by omega : n < 131075))
    have check : LogBand (Band.find n matchBands) :=
      of_decide_eq_true (List.all_eq_true.mp match_prices _ mem)
    simp only [LogBand,found,Option.getD_some] at check
    obtain ⟨cap,le,lt⟩ := check (by omega)
    have floor : b.width ≤ (n-3).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have top : (n-3).log2 < b.width+1 := (Nat.log2_lt (by omega)).mpr (by omega)
    rw [lengthFee,cap,extraML,Band.selected_at found]
    omega

theorem ordered (p : Limits) : OrderedPrice p price := by
  intro d e n pos le _
  have mono : (d+3).log2 ≤ (e+3).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  simp only [price,offsetFee,firstPrice,updateBits]
  by_cases same : (d+3).log2 = (e+3).log2
  · simp [same]
  · split <;> split <;> omega

def restricted (k : Nat) : Limits := { Group.limits with maxLength := min 131072 k }

def separate (k : Nat) : Separate (restricted k) price where
  lengthCost := fastLength
  distanceCost := offsetFee
  agrees := by
    intro d n _ range
    have hi : n ≤ min 131072 k := range.2.2.2
    rw [fast_length range.2.2.1 (by omega)];rfl

theorem expand {h xs : Bytes} {ts : List Token} {k : Nat}
    (valid : Expands (restricted k) h ts xs) : Expands Group.limits h ts xs := by
  induction valid with
  | nil => exact .nil _
  | @cons h t ts a b head _ ih =>
    refine .cons ?_ ih
    cases t with
    | lit => exact head
    | copy d n =>
      obtain ⟨⟨win,pos,lo,hi⟩,len,copy⟩ := head
      exact ⟨⟨win,pos,lo,Nat.le_trans hi (Nat.min_le_left ..)⟩,len,copy⟩

def graph (k buckets depth : Nat) (xs : Bytes) :=
  Graph.indexed (restricted k) xs.toArray buckets depth

def solver (k buckets depth : Nat) (xs : Bytes) : Solver (graph k buckets depth xs) price :=
  intervals (graph k buckets depth xs) price (Graph.order _ _ _ _) (ordered _) (separate k)

def source (k buckets depth : Nat) : Group.Source where
  tokens xs := parse (solver k buckets depth xs) 0
  valid xs := expand (k := k) ((parse_initial (restricted k) [] xs _).mp
    (Graph.legal_route (parse_valid (solver k buckets depth xs) 0)))

theorem minimum_on_graph {k buckets depth : Nat} {xs : Bytes} {ts : List Token}
    (path : (graph k buckets depth xs).Route 0 ts) :
    score (source k buckets depth) xs ≤ sum price ts :=
  parse_min (solver k buckets depth xs) (Nat.zero_le _) path

theorem unrestricted (buckets : Nat) (other : Group.Source) (xs : Bytes) :
    score (source 131072 buckets 131071) xs ≤ score other xs := by
  apply minimum_on_graph
  exact (Graph.complete_iff (by decide : 3 ≤ (restricted 131072).minLength)
    (by decide : (restricted 131072).window ≤ 131071)).mpr
    ((parse_initial Group.limits [] xs _).mpr (other.valid xs))

end RCompress.Zstd.Estimate
