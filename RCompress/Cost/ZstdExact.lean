import RCompress.Formats.Zstd.ExactSource

namespace RCompress.Zstd.BitPath
open RCompress.Zstd.Quotient Group

/-- The only variable header effects after bit optimization have
    two thresholds each. -/
def overhead (n : Nat) := literalHeader n + amount (n/3) - 2

theorem overhead_range (n : Nat) : overhead n ≤ 4 := by
  unfold overhead literalHeader amount
  repeat' first | omega | split

theorem overhead_zero {n : Nat} (small : n < 32) : overhead n = 0 := by
  simp [overhead,literalHeader,amount,small,show n/3 < 128 by omega]

theorem monotone {m n : Nat} (le : m ≤ n) : overhead m ≤ overhead n := by
  have a : literalHeader m ≤ literalHeader n := by
    unfold literalHeader
    repeat' first | omega | split
  have b : amount (m/3) ≤ amount (n/3) := by
    unfold amount
    repeat' first | omega | split
  unfold overhead
  omega

variable {xs : Bytes}

theorem header_bound (pool : Bytes) (le : pool.length ≤ xs.length) :
    (Literals.store pool).length ≤ pool.length + literalHeader xs.length := by
  have high : literalHeader pool.length ≤ literalHeader xs.length := by
    unfold literalHeader
    repeat' first | omega | split
  rw [Literals.store]
  split
  next rle =>
    rw [List.length_append,List.length_singleton,raw_eq]
    omega
  next =>
    rw [List.length_append,raw_eq]
    omega

theorem direct_size (src : Source) (small : xs.length ≤ 131072) :
    Estimate.trial src xs = (Literals.store (Group.literals src xs)).length +
      sectionSize (tally (sequences src xs)) := by
  have run := projected src .rfc initial [] small
  have ok := (section_ok false none run small).2.2.2.2
  rw [Estimate.trial,size_eq (qs := sequences src xs) ok]

theorem byte_bounds (src : Source) (last : Bool) (small : xs.length ≤ 131072) :
    let p := score (src.tokens xs)
    let trial := Estimate.trial src xs
    trial ≤ p/8 + 4 + overhead xs.length ∧
    (trial < (selectBlock last xs).payload.length → p/8 + 4 ≤ trial) := by
  have run := Group.projected src .rfc initial [] small
  have total := Group.count run
  have literals := header_bound (Group.literals src xs) (xs := xs) (by omega)
  have raw : Estimate.trial src xs < (selectBlock last xs).payload.length →
      (Group.literals src xs).length + 1 ≤ (Literals.store (Group.literals src xs)).length := by
    intro win
    exact Estimate.raw_when_better src last xs (by unfold Estimate.trial at win;omega)
  have amountLo : 1 ≤ amount (sequences src xs).length := by
    rw [← amount_eq];exact (Estimate.amount_size _).1
  have amountHi : amount (sequences src xs).length ≤ amount (xs.length/3) := by
    unfold amount
    repeat' first | omega | split
  have h := direct_size src small
  have bill : score (src.tokens xs) = 8*(Group.literals src xs).length +
      (if (tally (sequences src xs)).count = 0 then 0 else 17) +
      (tally (sequences src xs)).bits := by simp [score,key,Group.literals,sequences];rfl
  simp only [bill,sectionSize,count_eq,overhead] at h ⊢
  by_cases empty : (sequences src xs).length = 0
  · have eq : sequences src xs = [] := List.length_eq_zero_iff.mp empty
    have all := run.account
    simp only [eq,List.map_nil,List.sum_nil,Nat.add_zero] at all
    have seed := select_no_larger last xs
    rw [Block.length] at seed
    rw [ite_eq_left empty] at h
    rw [ite_eq_left empty]
    omega
  · rw [ite_eq_right empty] at h
    rw [ite_eq_right empty]
    omega

theorem block_bound {a b : Source} (better : favors a b) (s t : Tracks) (flag opt : Bool)
    (small : xs.length ≤ 131072) :
    (pick (engine a opt) s xs flag).1.bytes.length ≤
      (pick (engine b false) t xs flag).1.bytes.length + overhead xs.length := by
  have le := explicit_bound a opt s t xs small
  rw [Estimate.trial_length] at le
  rw [pick_size,pick_size,Estimate.trial_length]
  have first := (byte_bounds a flag small).1
  have second := (byte_bounds b flag small).2
  have := better xs small
  by_cases hit : Estimate.trial b xs < (selectBlock flag xs).payload.length <;> omega

theorem plan_bound {a b : Source} (better : favors a b) (opt : Bool) {n size : Nat}
    (small : size ≤ 131072) (fit : xs.length ≤ (n+1)*size) (s t : Tracks) :
    (body (plan (engine a opt) size s xs n)).length ≤
      (body (plan (engine b false) size t xs n)).length + (n+1)*overhead size := by
  induction n generalizing xs s t with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at fit
    have one := block_bound better s t true opt (Nat.le_trans fit small)
    have cap := monotone fit
    simp [plan,body]
    omega
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    have first : (xs.take size).length ≤ size := by rw [List.length_take];omega
    have tail : (xs.drop size).length ≤ (n+1)*size := by rw [List.length_drop];omega
    have one := block_bound better s t false opt (Nat.le_trans first small)
    have cap := monotone first
    have rest := ih tail (pick (engine a opt) s (xs.take size) false).2
      (pick (engine b false) t (xs.take size) false).2
    simp only [body,plan,List.flatMap_cons,List.length_append] at rest ⊢
    rw [Nat.succ_mul]
    omega

theorem wire_bound {a b : Source} (better : favors a b) (opt : Bool) (requested : Nat) (xs : Bytes) :
    (frame (engine a opt) requested xs).length ≤
      (frame (engine b false) requested xs).length +
        (turns xs (width requested)+1)*overhead (width requested) := by
  have le := plan_bound better opt (size := width requested) (Nat.min_le_left ..)
    (enough xs requested) noTracks noTracks
  rw [frame,frame,blocks_eq,blocks_eq,List.length_append,List.length_append]
  omega

theorem four_bytes (buckets requested : Nat) (opt : Bool) (xs : Bytes) :
    (frame (engine (full buckets) opt) requested xs).length ≤
      (frame (engine Estimate.oracle false) requested xs).length +
        4*(turns xs (width requested)+1) := by
  have le := wire_bound (full_favors buckets Estimate.oracle) opt requested xs
  rw [Nat.mul_comm 4]
  exact Nat.le_trans le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (overhead_range _)) _)

theorem small_exact (buckets requested : Nat) (xs : Bytes) (tiny : width requested < 32) :
    (frame (engine (full buckets) false) requested xs).length =
      (frame (engine Estimate.oracle false) requested xs).length := by
  have le := wire_bound (full_favors buckets Estimate.oracle) false requested xs
  rw [overhead_zero tiny,Nat.mul_zero,Nat.add_zero] at le
  exact Nat.le_antisymm le (Estimate.oracle_frame _ _ _)

end RCompress.Zstd.BitPath
