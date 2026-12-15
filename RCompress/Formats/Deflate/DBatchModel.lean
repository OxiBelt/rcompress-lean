import RCompress.Formats.Deflate.PriceStatistics

namespace RCompress.Weighted

theorem extend {ws xs : List Nat} {n m : Nat} (ok : Fits ws n xs) (le : n ≤ m) :
    Fits ws m xs := by
  induction ws generalizing xs n m with
  | nil => cases xs <;> exact ok
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨bound,rest⟩ := ok
      exact ⟨Nat.le_trans bound le,ih rest (by omega)⟩

theorem append {ws wt xs ys : List Nat} {n m : Nat} (ok : Fits ws n xs) (more : Fits wt m ys) :
    Fits (ws++wt) (n+m) (xs++ys) := by
  induction ws generalizing xs n with
  | nil =>
    cases xs with
    | nil => exact extend more (Nat.le_add_left ..)
    | cons => contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨bound,rest⟩ := ok
      rw [List.cons_append,List.cons_append,Fits,show n+m-a*cost w = n-a*cost w+m by omega]
      exact ⟨by omega,ih rest⟩

theorem separate {xs ys us vs : List Nat} (eq : xs ++ us = ys ++ vs)
    (size : xs.length = ys.length) : xs = ys ∧ us = vs := by
  have left := congrArg (List.take xs.length) eq
  have right := congrArg (List.drop xs.length) eq
  rw [List.take_left,List.take_left' size.symm] at left
  rw [List.drop_left,List.drop_left' size.symm] at right
  exact ⟨left,right⟩

end RCompress.Weighted

namespace RCompress.Deflate.Describe.Pulse.JointKey
open Joint

def values := (List.range 15).map (·+1)
def charge (bs : List Batch) (ws : List Nat) :=
  (ws.map fun w => (stats bs w).mass).sum

def prices (n : Nat) := (List.replicate n (Bank.prices false)).flatten

def coords (bs : List Batch) (ws : List Nat) :=
  ws.flatMap fun w => (stats bs w).coords

theorem active (w : Nat) : w ∈ values ↔ 0 < w ∧ w < 16 := by
  rw [values,List.mem_map]
  constructor
  · rintro ⟨a,mem,rfl⟩
    have := List.mem_range.mp mem
    omega
  · intro h
    exact ⟨w-1,List.mem_range.mpr (by omega),by omega⟩

theorem appropriate (bs : List Batch) (ws : List Nat) :
    Weighted.Fits (prices ws.length) (charge bs ws) (coords bs ws) := by
  induction ws with
  | nil => exact trivial
  | cons w ws ih =>
    have ok : Bank.Domain false (stats bs w).mass (stats bs w) :=
      ⟨(Bank.built _).1,by simp [Bank.charge]⟩
    simp only [coords,prices,charge,List.length_cons,List.replicate_succ,List.flatten_cons,
      List.flatMap_cons,List.map_cons,List.sum_cons]
    exact Weighted.append (Bank.forward ok) ih

end RCompress.Deflate.Describe.Pulse.JointKey

namespace RCompress.Deflate.Describe.Pulse.JointKey
open Joint

theorem per_value (x : Batch) (bs : List Batch) (w : Nat) :
    (stats (x::bs) w).mass = (stats bs w).mass + if x.value = w then x.size else 0 := by
  rw [stats,stats,(Bank.built _).2.1,(Bank.built _).2.1]
  by_cases eq : x.value = w <;> simp [group,eq,Nat.add_comm]

theorem add (x : Batch) (bs : List Batch) {ws : List Nat} (unique : ws.Nodup) :
    charge (x::bs) ws = charge bs ws + if x.value ∈ ws then x.size else 0 := by
  induction ws with
  | nil => simp [charge]
  | cons w ws ih =>
    obtain ⟨absent,keep⟩ := List.nodup_cons.mp unique
    have tail := ih keep
    unfold charge at tail ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,per_value,tail]
    by_cases eq : x.value = w
    · simp [eq,absent];omega
    · simp [eq,Nat.add_assoc]

theorem bounded (bs : List Batch) {ws : List Nat} (unique : ws.Nodup) :
    charge bs ws ≤ (bs.map Batch.size).sum := by
  induction bs with
  | nil =>
    unfold charge
    induction ws with
    | nil => exact Nat.le_refl _
    | cons w ws ih =>
      have h := ih (List.nodup_cons.mp unique).2
      simpa [stats,group,collect,Bank.mass] using h
  | cons x bs ih =>
    rw [add _ _ unique,List.map_cons,List.sum_cons]
    split <;> omega

theorem shared (bs : List Batch) :
    (stats bs 0).mass + charge bs values ≤ (bs.map Batch.size).sum :=
  bounded bs (ws := 0::values) (by decide +kernel)

theorem capacity (xs : List Nat) (cap : xs.length ≤ 318) :
    (stats (batches xs) 0).mass + charge (batches xs) values ≤ 318 := by
  have le := shared (batches xs)
  rw [batch_size] at le
  exact Nat.le_trans le cap

end RCompress.Deflate.Describe.Pulse.JointKey

namespace RCompress.Deflate.Describe.Pulse.JointKey
open Joint

theorem identify {bs cs : List Batch} {ws : List Nat}
    (h : coords bs ws = coords cs ws) : ∀ w ∈ ws, stats bs w = stats cs w := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [coords,List.flatMap_cons] at h
    obtain ⟨head,tail⟩ := Weighted.separate h rfl
    rw [List.forall_mem_cons]
    refine ⟨?_,ih tail⟩
    have left := Bank.lift_coords (Bank.built (group bs w)).1
    have right := Bank.lift_coords (Bank.built (group cs w)).1
    exact left.symm.trans ((congrArg Bank.lift head).trans right)

theorem equal {bs cs : List Batch} : coords bs values = coords cs values ↔
    ∀ w, 0 < w → w < 16 → ∀ p, total p (group bs w) = total p (group cs w) := by
  constructor
  · intro h w a b
    exact (all a b).mp (identify h w ((active w).mpr ⟨a,b⟩))
  · intro eq
    unfold coords
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro w mem
    obtain ⟨lo,hi⟩ := (active w).mp mem
    rw [(all lo hi).mpr (eq w lo hi)]

def cache := Weighted.prepare (prices 15) 318

def encode (bs : List Batch) :=
  Weighted.lookup cache (prices 15) 0 (coords bs values)

def decode (i : Nat) :=
  Weighted.restore cache (prices 15) 0 318 i

theorem ready {xs : List Nat} (le : xs.length ≤ 318) :
    Weighted.Fits (prices 15) 318 (coords (batches xs) values) :=
  Weighted.extend (appropriate _ values)
    (Nat.le_trans (Nat.le_add_left ..) (capacity xs le))

theorem computed {xs : List Nat} (le : xs.length ≤ 318) :
    encode (batches xs) < Weighted.count (prices 15) 318 ∧
    decode (encode (batches xs)) = coords (batches xs) values := by
  have ok := ready le
  refine ⟨?_,Weighted.roundtrip ok⟩
  have v := Weighted.correct (Nat.le_refl _) ok
  rw [Nat.sub_self] at v
  rw [encode,cache,v]
  exact Weighted.bound ok

end RCompress.Deflate.Describe.Pulse.JointKey

namespace RCompress.Deflate.Describe.Pulse.JointKey
open Joint

set_option maxRecDepth 8192 in
theorem space : Weighted.count (prices 15) 318 =
    3491013833771929906761428129312988188286589132523512 := by decide +kernel

theorem bits {xs : List Nat} (le : xs.length ≤ 318) : encode (batches xs) < 2^172 := by
  have bound := (computed le).1
  rw [space] at bound
  exact Nat.lt_trans bound (by decide)

theorem preserves {xs ys : List Nat} (a : xs.length ≤ 318) (b : ys.length ≤ 318) :
    encode (batches xs) = encode (batches ys) ↔
      ∀ w, 0 < w → w < 16 → ∀ p, total p (group (batches xs) w) =
        total p (group (batches ys) w) := by
  rw [← equal]
  constructor
  · intro eq;rw [← (computed a).2,eq,(computed b).2]
  · intro eq;unfold encode;rw [eq]

end RCompress.Deflate.Describe.Pulse.JointKey

namespace RCompress.Deflate.Describe.Pulse.JointKey

def digits (n i : Nat) := (List.range n).map fun k => i / (4^k) % 4

def modulated (i : Nat) := (List.range 318).map fun j =>
  ((j / (1+i%21)) * (i/21) + (j/73)) % 16

def sample (n : Nat) := if n < 318 then (List.range (4^n)).map (digits n) else
  (List.range 1024).map modulated

theorem lost :
    coords (batches [1,0,1]) values = coords (batches [1,1,0]) values ∧
    coords (batches [1,0,1]) values = coords (batches [1,0,0,1]) values ∧
    stats (batches [1,0,1]) 0 ≠ stats (batches [1,0,0,1]) 0 := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse.JointKey
