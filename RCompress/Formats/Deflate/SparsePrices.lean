import RCompress.Formats.Deflate.PackedPrices

namespace RCompress.Weighted

/-- Omit both array reads at zero multiplicity. -/
def sparse : Cache → List Nat → Nat → List Nat → Nat
  | row::rows,w::ws,k,a::xs =>
    if a = 0 then sparse rows ws k xs else
      let next := k + a*cost w
      read row k - read row next + sparse rows ws next xs
  | _,_,_,_ => 0

def active (xs : List Nat) := (xs.filter (· != 0)).length

def visited : List Nat → Nat → List Nat → List Nat
  | w::ws,k,a::xs =>
    if a = 0 then visited ws k xs else
      let next := k + a*cost w
      k :: next :: visited ws next xs
  | _,_,_ => []

theorem sparse_eq (table : Cache) (ws : List Nat) (k : Nat) (xs : List Nat) :
    sparse table ws k xs = lookup table ws k xs := by
  induction table generalizing ws k xs with
  | nil => rfl
  | cons row rows ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      cases xs with
      | nil => rfl
      | cons a xs =>
        rw [sparse,lookup]
        by_cases zero : a = 0 <;> simp [zero,ih]

theorem visits {ws xs : List Nat} {k n : Nat} (ok : Fits ws n xs) :
    (visited ws k xs).length = 2*active xs ∧
      ∀ i ∈ visited ws k xs, i ≤ k+n := by
  induction ws generalizing k n xs with
  | nil =>
    cases xs with
    | nil => simp [visited,active]
    | cons => contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨bound,rest⟩ := ok
      obtain ⟨num,range⟩ := ih (k := k+a*cost w) rest
      rw [visited]
      by_cases zero : a = 0
      · subst a
        simpa [active] using And.intro num range
      · rw [ite_eq_right zero,List.length_cons,List.length_cons,num]
        refine ⟨by simp [active,zero];omega,?_⟩
        intro i mem
        rcases List.mem_cons.mp mem with h|h
        · omega
        rcases List.mem_cons.mp h with g|g
        · omega
        have := range _ g
        omega

end RCompress.Weighted

namespace RCompress.Weighted

def slack (ws : List Nat) (t : Nat) := (ws.map (fun w => t-cost w)).sum

theorem potential {ws xs : List Nat} {n : Nat} (ok : Fits ws n xs) (t : Nat) :
    t * active xs ≤ n + slack ws t := by
  induction ws generalizing n xs with
  | nil =>
    cases xs with
    | nil => simp [active]
    | cons => contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨le,right⟩ := ok
      have rem := ih right
      simp only [slack,List.map_cons,List.sum_cons] at rem ⊢
      by_cases zero : a = 0
      · have eq : active (a::xs) = active xs := by simp [active,zero]
        rw [eq];omega
      · have eq : active (a::xs) = active xs + 1 := by simp [active,zero]
        have floor : cost w ≤ a*cost w := Nat.le_mul_of_pos_left _ (by omega)
        rw [eq,Nat.mul_succ]
        omega

end RCompress.Weighted

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

theorem budget (p : Nat) : Weighted.slack (weights p) 6 ≤ 135 + 5*p := by
  induction p with
  | zero => decide +kernel
  | succ p ih =>
    rw [widen]
    have := Weighted.positive (p+1)
    unfold Weighted.slack at ih ⊢
    rw [List.map_cons,List.sum_cons]
    omega

theorem support {p : Nat} {xs : List Nat} (ok : Valid p xs) :
    Weighted.active xs ≤ 75 := by
  have size := Weighted.potential ok.2 6
  have le := ok.1
  have cap := budget p
  unfold limit at size
  omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

def sparse (bs : List Batch) :=
  let p := number bs
  base p + Weighted.sparse (grid.drop (17-p)) (weights p) (18*p) (vector bs)

def schedule (bs : List Batch) :=
  Weighted.visited (weights (number bs)) (18*(number bs)) (vector bs)

theorem equivalent (bs : List Batch) : sparse bs = key bs := by
  simp only [sparse,key,fast,Weighted.sparse_eq]

theorem reads {xs : List Nat} (size : xs.length ≤ 318) :
    (schedule (batches xs)).length ≤ 150 ∧
    ∀ i ∈ schedule (batches xs), i ≤ 318 := by
  have ok := valid size
  have le := ok.1
  have cap := support ok
  obtain ⟨length,safe⟩ := Weighted.visits (k := 18*number (batches xs)) ok.2
  rw [schedule,length]
  refine ⟨by omega,?_⟩
  intro i mem
  have := safe i mem
  unfold limit at this
  omega

theorem long_limit {xs : List Nat} (size : xs.length ≤ 318) :
    number (batches xs) ≤ 16 := by
  have le := reserved 0 xs
  have h := (Zero.valid (Zero.lengths (batches xs))).1
  have ct : (Zero.tall (Zero.lengths (batches xs))).length ≤
      (Joint.group (batches xs) 0).length := by
    rw [(Zero.preserved _).length_eq]
    have p := List.length_filter_le (fun k : Nat => !decide (k ≤ 17))
      (Zero.lengths (batches xs))
    unfold Zero.lengths at p
    rw [List.length_map] at p
    exact p
  simp only [extent] at le
  unfold number
  unfold Zero.lengths at h ct ⊢
  split at le <;> omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

def firstRun (w : Nat) :=
  List.replicate 7 w ++ if w ≤ 5 then List.replicate w 0 else []

def exampleWidths :=
  values.flatMap firstRun ++
  values.flatMap (List.replicate 4) ++
  values.flatMap (List.replicate 5) ++
  (values.take 10).flatMap (List.replicate 6) ++ [0,0,0]

theorem full : exampleWidths.length = 318 := by decide +kernel

theorem sharp : Weighted.active (vector (batches exampleWidths)) = 75 := by decide +kernel

theorem attained : (schedule (batches exampleWidths)).length = 150 := by
  have valid := valid (xs := exampleWidths) (Nat.le_of_eq full)
  rw [schedule,(Weighted.visits valid.2).1,sharp]

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

def densePrice (read : Nat) (bs : List Batch) := (122 + number bs) * (2*read)

def sparsePrice (read test : Nat) (bs : List Batch) :=
  (schedule bs).length * read + (122 + number bs)*test

theorem gain {xs : List Nat} (ok : xs.length ≤ 318) :
    (schedule (batches xs)).length + 94 ≤ densePrice 1 (batches xs) := by
  have := (reads ok).1
  unfold densePrice
  omega

theorem shortOnly : number (batches exampleWidths) = 0 := by decide +kernel

theorem threshold (read test : Nat) :
    (∀ xs : List Nat, xs.length ≤ 318 →
      sparsePrice read test (batches xs) ≤ densePrice read (batches xs)) ↔ 122*test ≤ 94*read := by
  constructor
  · intro ok
    have h := ok exampleWidths (Nat.le_of_eq full)
    rw [sparsePrice,densePrice,shortOnly,attained] at h
    omega
  · intro h xs ok
    have count := Nat.mul_le_mul_right read (reads ok).1
    have extra := Nat.mul_le_mul_left (number (batches xs)) (by omega : test ≤ 2*read)
    simp only [sparsePrice,densePrice,Nat.add_mul]
    omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket
