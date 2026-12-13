import RCompress.Algorithms.ZeroGrid

namespace RCompress.Deflate.Describe.Zeros
open RCompress.Deflate.Dynamic Joint

def tiny (n z : Nat) := if n = 0 ∨ 0 < z then some (n*z) else none

variable {n v : Nat} {p : Prices} {rs : List Run} {prev : Option Nat}

theorem direct_only (small : n ≤ 2) (ok : Plan p prev (List.replicate n 0) rs) :
    cost p rs = n*p 0 ∧ (n = 0 ∨ 0 < p 0) := by
  induction n generalizing prev rs with
  | zero => simp [ok.nil,cost]
  | succ n ih =>
    obtain ⟨r,tail,rfl,mem,later⟩ := take_first ok
    obtain ⟨legal,word,bound⟩ := available_iff.mp mem
    have raw : r.symbol < 16 := by
      unfold Run.count at bound
      split at bound
      · assumption
      · split at bound <;> omega
    have size : r.count = 1 := by rw [Run.count,ite_eq_left raw]
    rw [Run.value,ite_eq_left raw] at word
    have pos := legal.1
    rw [word] at pos
    rw [size,Nat.add_sub_cancel] at later
    have tailCost := (ih (by omega) later).1
    refine ⟨?_,.inr pos⟩
    rw [cost_cons,tailCost,charge,word,Nat.succ_mul,show countBits 0 = 0 by rfl]
    omega

theorem only_plan (pos : 0 < p 0) (n : Nat) (prev : Option Nat) :
    Plan p prev (List.replicate n 0) (List.replicate n ⟨0,0⟩) := by
  induction n generalizing prev with
  | zero => exact .empty _
  | succ n ih =>
    have one : Allowed p prev ⟨0,0⟩ := ⟨pos,⟨by decide,.inl (by decide)⟩,by decide⟩
    rw [List.replicate_succ,List.replicate_succ]
    exact .step one (ih (some 0))

theorem tiny_min (p : Prices) (small : n ≤ 2) :
    Minimum (attainable p n) (tiny n (p 0)) := by
  constructor
  · intro x hit
    rw [tiny] at hit
    split at hit
    next ok =>
      cases hit
      rcases ok with rfl | pos
      · exact ⟨[],.empty _,by simp [cost]⟩
      · have plan := only_plan pos n none
        exact ⟨_,plan,(direct_only small plan).1⟩
    next => contradiction
  · rintro x ⟨ys,plan,rfl⟩
    obtain ⟨price,visible⟩ := direct_only small plan
    exact ⟨_,ite_eq_left visible,Nat.le_of_eq price.symm⟩

theorem tiny_add (a b z : Nat) : plus (tiny a z) (tiny b z) = tiny (a+b) z := by
  by_cases active : 0 < z
  · simp [tiny,active,plus,Nat.add_mul]
  · by_cases left : a = 0 <;> by_cases right : b = 0 <;>
      simp [tiny,plus,active,left,right]

theorem isolated (p : Prices) (ms : List Batch) (zeros : ∀ m ∈ ms, m.value = 0)
    (small : ∀ m ∈ ms, m.size ≤ 2) :
    total p ms = tiny ((ms.map Batch.size).sum) (p 0) := by
  induction ms with
  | nil => simp [tiny]
  | cons m ms ih =>
    obtain ⟨eq,tail⟩ := List.forall_mem_cons.mp zeros
    obtain ⟨le,rest⟩ := List.forall_mem_cons.mp small
    rw [total_cons,ih tail rest,rate,one,eq,(piece_min p m.size).unique (tiny_min p le),
      tiny_add,List.map_cons,List.sum_cons]

inductive Index where
  | isolated (count : Nat)
  | shared (grid : Grid)

def chooseIndex (bs : List Batch) (r : Nat) :=
  let runs := group bs 0
  if longest runs ≤ 2 then Index.isolated (runs.map Batch.size).sum
  else Index.shared (Zeros.prepare bs r)

def Index.price (index : Index) (a c z : Nat) :=
  match index with
  | .isolated n => tiny n z
  | .shared grid => lookup grid a c z

theorem index_eq {bs : List Batch} (bound : Bound bs) (r a c z : Nat)
    (small : a < 8) (last : z < 8) :
    (chooseIndex bs r).price a c z = zeros bs r a c z := by
  simp only [chooseIndex]
  split
  next short =>
    have all : ∀ t ∈ group bs 0, t.value = 0 :=
      fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2
    rw [zeros,isolated _ _ all ((size_range _ _).mp short)]
    rfl
  next => exact lookup_eq bound r a c z small last

end RCompress.Deflate.Describe.Zeros
