import RCompress.Prefix.PackedRank

namespace RCompress.PrefixCode.PM

theorem mass_cap {ns : List Nat} {n : Nat} (room : ∀ k ∈ ns, k ≤ n) :
    mass ns + n ≤ n * 2^ns.length := by
  induction ns with
  | nil => simp [mass]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp room
    rw [mass,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    have := ih tail
    omega

theorem ends_at {xs : List Nat} {k n b : Nat} (many : 2 ≤ n)
    (ok : Admitted n b (xs ++ [k])) (sorted : Sorted (xs ++ [k])) : k = n := by
  obtain ⟨len,fit,above⟩ := ok
  have le := fit k (by simp)
  apply Nat.le_antisymm le
  apply Nat.le_of_not_gt
  intro less
  obtain ⟨_,_,both⟩ := List.pairwise_append.mp sorted
  have bounded (x) (h : x ∈ xs ++ [k]) : x ≤ n-1 := by
    rcases List.mem_append.mp h with front | last
    · have := both x front k List.mem_cons_self;omega
    · rw [List.mem_singleton.mp last];omega
  have cap := mass_cap bounded
  rw [len] at cap
  omega

theorem trace_last (base front : Prices) (n : Nat) :
    ∃ mask, trace base front (n+1) = trace base front n ++ [mask] := by
  induction n generalizing front with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨mask,eq⟩ := ih (promote base front).values
    exact ⟨mask,by rw [trace,eq];rfl⟩

def Take.attach (r : Take) (more : List Nat) := Take.mk r.now (r.above ++ more)

theorem attach_eq (k : Nat) (ms : List (List UInt8)) (rest : List Nat) :
    ms.foldr pullMask ⟨k,rest⟩ = (decodeMasks k ms).attach rest := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldr_cons,ih]
    rfl

theorem tail_counts (k : Nat) (ms : List (List UInt8)) (last : List UInt8) :
    (decodeMasks k (ms ++ [last])).counts =
      (decodeMasks (2*rank last k) ms).counts ++ [k-rank last k] := by
  rw [decodeMasks,List.foldr_append]
  change (ms.foldr pullMask ⟨2*rank last k,[k-rank last k]⟩).counts = _
  rw [attach_eq];rfl

def shortened (xs : Prices) (b : Nat) :=
  if b ≤ 1 then [xs.length]
  else (decodeMasks (2*(xs.length-2)) (trace xs xs (b-2))).counts ++ [xs.length]

theorem omitted {xs : Prices} {b : Nat} (depth : 0 < b) (many : 2 ≤ xs.length)
    (room : xs.length ≤ 2^b) (sorted : Sorted (selection xs b)) (order : Sorted xs) :
    selection xs b = shortened xs b := by
  obtain _|n := b
  · contradiction
  obtain _|d := n
  · have small : xs.length = 2 := by have : 2^1 = 2 := rfl;omega
    simp [selection,solve,Take.counts,shortened,small]
  have ok := (feasible order depth room).1
  obtain ⟨last,eq⟩ := trace_last xs xs d
  unfold selection at ok sorted ⊢
  simp only [Nat.add_sub_cancel,← recover,eq,tail_counts] at ok sorted ⊢
  have forced := ends_at many ok sorted
  have count : rank last (2*(xs.length-1)) = xs.length-2 := by omega
  rw [forced,count,shortened,ite_eq_right (by omega)]
  rfl

def fast (weights : Prices) (b : Nat) :=
  let ids := order weights
  let xs := adjusted b (permute weights ids)
  restore ids (scan weights.length (shortened xs b))

theorem fast_eq {weights : Prices} {b : Nat} (depth : 0 < b)
    (many : 2 ≤ weights.length) (room : weights.length ≤ 2^b) :
    fast weights b = train weights b := by
  obtain ⟨perm,sorted⟩ := ranked weights
  let xs := adjusted b (permute weights (order weights))
  have span := permute_size (xs := weights) perm
  have size : xs.length = weights.length := (adjusted_size ..).trans span
  have sorted' : Sorted xs := adjusted_sorted sorted b
  have nesting : Sorted (selection xs b) :=
    selected_sorted sorted depth (by omega) (by omega)
  have trim := omitted depth (by omega : 2 ≤ xs.length) (by omega) nesting sorted'
  have here : compact weights b = restore (order weights) (scan xs.length (selection xs b)) := by
    unfold compact selection
    dsimp only
    rw [recover]
  rw [← compact_eq depth many room,here,trim,size]
  rfl

end RCompress.PrefixCode.PM
