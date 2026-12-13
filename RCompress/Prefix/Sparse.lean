import RCompress.Prefix.OmitTop
import RCompress.Prefix.Book

namespace RCompress.PrefixCode.PM

/-! At a wire boundary, width zero means an omitted symbol. Project the
    histogram to its positive support. An empty alphabet uses no codes,
    a singleton uses the format's positive one-bit convention. -/

def active (xs : Prices) := xs.filter (fun x => 0 < x)

def dense (xs : Prices) (b : Nat) :=
  if xs.length ≤ 1 then List.replicate xs.length 1 else fast xs b

def insertZeros : List Nat → List Nat → List Nat
  | [],_ => []
  | 0::xs,ls => 0 :: insertZeros xs ls
  | (_+1)::xs,ls => ls.headD 0 :: insertZeros xs ls.tail

def compress : List Nat → List Nat → List Nat
  | [],_ => []
  | 0::xs,ls => compress xs ls.tail
  | (_+1)::xs,ls => ls.headD 0 :: compress xs ls.tail

def sparse (weights : Prices) (b : Nat) := insertZeros weights (dense (active weights) b)

def Covers (weights ls : List Nat) := ∀ i, 0 < width weights i → 0 < width ls i

variable {weights ls tail : List Nat} {b n x : Nat}

@[simp] theorem active_zero (weights : Prices) : active (0::weights) = active weights := by
  simp [active]

@[simp] theorem active_cons (x : Nat) (weights : Prices) :
    active ((x+1)::weights) = (x+1) :: active weights := by simp [active]

theorem active_bound (weights : Prices) : (active weights).length ≤ weights.length :=
  List.length_filter_le ..

theorem dense_ok (depth : 0 < b) (room : weights.length ≤ 2^b) :
    let code := dense weights b
    code.length = weights.length ∧ (∀ l ∈ code, 0 < l ∧ l ≤ b) ∧
    (if weights.length ≤ 1 then code = List.replicate weights.length 1
      else used code b = 2^b) := by
  unfold dense
  split
  next small =>
    refine ⟨by simp,?_,rfl⟩
    intro k mem
    rw [List.eq_of_mem_replicate mem]
    exact ⟨by decide,depth⟩
  next big =>
    have many : 2 ≤ weights.length := by omega
    rw [fast_eq depth many room]
    have full := trained depth many room
    exact ⟨full.size,full.active,full.filled⟩

@[simp] theorem insert_length (weights ls : List Nat) :
    (insertZeros weights ls).length = weights.length := by
  induction weights generalizing ls with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [insertZeros,ih]

theorem insert_support (size : ls.length = (active weights).length)
    (positive : ∀ k ∈ ls, 0 < k) (i : Nat) :
    0 < width (insertZeros weights ls) i ↔ 0 < width weights i := by
  induction weights generalizing i ls with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | zero =>
      simp only [active_zero] at size
      cases i
      · simp [insertZeros,width]
      · exact ih size positive _
    | succ x =>
      simp only [active_cons,List.length_cons] at size
      cases ls with
      | nil => contradiction
      | cons k ks =>
        obtain ⟨head,tail⟩ := List.forall_mem_cons.mp positive
        cases i
        · simp [insertZeros,width,head]
        · exact ih (Nat.succ.inj size) tail _

theorem reinsert (size : ls.length = (active weights).length) (b : Nat) :
    used (insertZeros weights ls) b = used ls b ∧
    (insertZeros weights ls).count 1 = ls.count 1 ∧
    (∀ k ∈ insertZeros weights ls, k = 0 ∨ k ∈ ls) ∧
    pathCost weights (insertZeros weights ls) = pathCost (active weights) ls := by
  induction weights generalizing ls with
  | nil =>
    have eq : ls = [] := List.length_eq_zero_iff.mp size
    subst ls;simp [insertZeros,active]
  | cons x xs ih =>
    cases x with
    | zero =>
      obtain ⟨a,c,d,f⟩ := ih (ls := ls) (by simpa using size)
      simp [insertZeros,contribution,a,c,f]
      exact d
    | succ x =>
      simp only [active_cons,List.length_cons] at size
      cases ls with
      | nil => contradiction
      | cons l ls =>
        obtain ⟨a,c,d,f⟩ := ih (Nat.succ.inj size)
        simp only [insertZeros,List.headD_cons,List.tail_cons,contribution,List.count_cons,
          List.forall_mem_cons,active_cons,path_cons,a,c,f]
        simp [List.mem_cons]
        grind

theorem Covers.later (ok : Covers (x::weights) ls) : Covers weights ls.tail := by
  intro j h
  have high := ok (j+1) h
  simpa [width] using high

theorem projection (ok : Covers weights ls) :
    let ys := compress weights ls
    ys.Sublist ls ∧ ys.length = (active weights).length ∧ (∀ k ∈ ys, 0 < k) ∧
      pathCost (active weights) ys = pathCost weights ls := by
  induction weights generalizing ls with
  | nil => simp [compress,active,pathCost]
  | cons x xs ih =>
    obtain ⟨sub,len,pos,eq⟩ := ih ok.later
    cases x with
    | zero =>
      rw [compress,active_zero]
      refine ⟨sub.trans (List.tail_sublist _),len,pos,?_⟩
      rw [eq]
      cases ls <;> simp [pathCost]
    | succ x =>
      have first := ok 0 (by simp [width])
      cases ls with
      | nil => simp [width] at first
      | cons l ls =>
        simp only [compress,List.headD_cons,List.tail_cons,active_cons,path_cons] at *
        exact ⟨sub.cons_cons l,by rw [List.length_cons,List.length_cons,len],
          List.forall_mem_cons.mpr ⟨first,pos⟩,by rw [eq]⟩

theorem Fits_sublist (ok : Fits ls b) (sub : tail.Sublist ls) : Fits tail b := by
  have mono (d : Nat) : used tail d ≤ used ls d := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [used,used]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (sub.count_le _)
  exact ⟨Nat.le_trans (mono _) ok.1,fun k m => ok.2 k (sub.subset m)⟩

theorem small_ok (depth : 0 < b) (small : n ≤ 1) :
    used (List.replicate n 1) b ≤ 2^b := by
  have positive : ∀ k ∈ List.replicate n 1, 0 < k ∧ k ≤ b :=
    fun k m => by rw [List.eq_of_mem_replicate m];exact ⟨by decide,depth⟩
  rw [occupancy positive]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · simp [area]
  · simp [area]
    exact Nat.pow_le_pow_right (by decide) (by omega)

structure Sparse (weights ls : List Nat) (b : Nat) : Prop where
  size : ls.length = weights.length
  fits : Fits ls b
  support : ∀ i, 0 < width ls i ↔ 0 < width weights i
  shape : used ls b = 2^b ∨ ((ls.all (· ≤ 1)) = true ∧ ls.count 1 ≤ 1)

theorem sparse_ok (depth : 0 < b) (room : (active weights).length ≤ 2^b) :
    Sparse weights (sparse weights b) b := by
  obtain ⟨sz,live,e⟩ := dense_ok depth room
  obtain ⟨usedEq,countEq,mem,_⟩ := reinsert (weights := weights) sz b
  have range : ∀ k ∈ sparse weights b, k ≤ b := by
    intro k h
    rcases mem k h with rfl | hit
    · exact Nat.zero_le _
    · exact (live k hit).2
  refine ⟨insert_length ..,⟨?_,range⟩,insert_support sz (fun _ h => (live _ h).1),?_⟩
  · rw [sparse,usedEq]
    split at e
    next small => rw [e];exact small_ok depth small
    next => exact Nat.le_of_eq e
  · rw [sparse,usedEq,countEq]
    split at e
    next small =>
      right
      constructor
      · apply List.all_eq_true.mpr
        intro k h
        rcases mem k h with rfl | hit
        · decide
        · rw [e] at hit
          rw [List.eq_of_mem_replicate hit];decide
      · rw [e];simpa
    next => exact .inl e

theorem dense_min (depth : 0 < b) (room : weights.length ≤ 2^b)
    (same : ls.length = weights.length) (ok : Fits ls b) (live : ∀ k ∈ ls, 0 < k) :
    pathCost weights (dense weights b) ≤ pathCost weights ls := by
  rw [dense]
  split
  next small =>
    cases weights with
    | nil =>
      have := List.length_eq_zero_iff.mp same
      subst ls;exact Nat.le_refl _
    | cons a rest =>
      have empty : rest = [] := by simpa using small
      subst rest
      obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp same
      simpa [pathCost] using Nat.mul_le_mul_left a (show 1 ≤ k from live k List.mem_cons_self)
  next many =>
    have fit : Kraft weights.length b ls :=
      ⟨same,ok.2,by rw [← occupancy (fun k m => ⟨live k m,ok.2 k m⟩)];exact ok.1⟩
    rw [fast_eq depth (by omega) room]
    exact (train_min depth room fit).1

theorem sparse_min (depth : 0 < b) (room : (active weights).length ≤ 2^b)
    (ok : Fits ls b) (covers : Covers weights ls) :
    pathCost weights (sparse weights b) ≤ pathCost weights ls := by
  obtain ⟨sub,size,live,price⟩ := projection covers
  have len := (dense_ok depth room).1
  rw [sparse,(reinsert (weights := weights) len b).2.2.2,← price]
  exact dense_min depth room size (Fits_sublist ok sub) live

end RCompress.PrefixCode.PM
