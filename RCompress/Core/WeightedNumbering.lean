import RCompress.Core.Numbering

namespace RCompress.Weighted

/-- Coordinates have the same arity as the prices. Prices are at least one. -/
def cost (w : Nat) := max 1 w

def Fits : List Nat → Nat → List Nat → Prop
  | [],_,[] => True
  | w::ws,n,v::vs => v * cost w ≤ n ∧ Fits ws (n - v * cost w) vs
  | _,_,_ => False

def step (w : Nat) : List Nat → List Nat
  | [] => []
  | x::rest =>
    let ys := step w rest
    (x + (ys[w-1]?).getD 0) :: ys

def cells : List Nat → Nat → List Nat
  | [],n => List.replicate (n+1) 1
  | w::ws,n => step w (cells ws n)

def count (ws : List Nat) (n : Nat) := (cells ws n).headD 0

theorem positive (w : Nat) : 0 < cost w := Nat.le_max_left ..

theorem size (ws : List Nat) (n : Nat) : (cells ws n).length = n+1 := by
  have same (w : Nat) (xs : List Nat) : (step w xs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [step,ih]
  induction ws with
  | nil => simp [cells]
  | cons w ws ih => rw [cells,same,ih]

theorem grow (ws : List Nat) (n : Nat) :
    cells ws (n+1) = count ws (n+1) :: cells ws n := by
  induction ws with
  | nil => simp [cells,count,List.replicate_succ]
  | cons w ws ih =>
    unfold count
    rw [cells,ih]
    rfl

theorem at_zero (ws : List Nat) : cells ws 0 = [1] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [cells,ih,step]

theorem head (ws : List Nat) (n : Nat) :
    (cells ws n)[0]? = some (count ws n) := by
  cases n with
  | zero => simp [count,at_zero]
  | succ n => rw [grow];rfl

theorem entry (ws : List Nat) {n i : Nat} (ok : i ≤ n) :
    (cells ws n)[i]? = some (count ws (n-i)) := by
  induction i generalizing n with
  | zero => exact head ws n
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [grow,List.getElem?_cons_succ,Nat.succ_sub_succ_eq_sub]
      exact ih (by omega)

end RCompress.Weighted

namespace RCompress.Weighted

@[simp] theorem unit (n : Nat) : count [] n = 1 := by
  simp [count,cells,List.replicate_succ]

theorem recurrence (w : Nat) (ws : List Nat) (n : Nat) :
    count (w::ws) n = count ws n +
      if cost w ≤ n then count (w::ws) (n-cost w) else 0 := by
  have pos := positive w
  cases n with
  | zero => simp [count,at_zero,Nat.ne_of_gt pos]
  | succ n =>
    conv => lhs;rw [count,cells,grow,step,List.headD_cons]
    change count ws (n+1) + ((cells (w::ws) n)[w-1]?).getD 0 = _
    have wh : cost w = (w-1)+1 := by unfold cost;omega
    split
    · rw [entry _ (show w-1 ≤ n by omega),Option.getD_some]
      rw [show n-(w-1) = n+1-cost w by omega]
    · rw [List.getElem?_eq_none (by rw [size];omega)];rfl

theorem nonzero (ws : List Nat) (n : Nat) : 0 < count ws n := by
  induction ws with
  | nil => simp
  | cons w ws ih => rw [recurrence];omega

theorem includes (w : Nat) (ws : List Nat) (n : Nat) :
    count ws n ≤ count (w::ws) n := by
  rw [recurrence];omega

end RCompress.Weighted

namespace RCompress.Weighted

def skip (w : Nat) (ws : List Nat) (n a : Nat) :=
  count (w::ws) n - count (w::ws) (n - a * cost w)

def rank : List Nat → Nat → List Nat → Nat
  | w::ws,n,a::xs => skip w ws n a + rank ws (n-a*cost w) xs
  | _,_,_ => 0

def splitAt (w : Nat) (ws : List Nat) (n i : Nat) : Nat × Nat :=
  if cost w ≤ n ∧ count ws n ≤ i then
    let (a,j) := splitAt w ws (n-cost w) (i-count ws n)
    (a+1,j)
  else (0,i)
termination_by n
decreasing_by have := positive w;omega

def unrank : List Nat → Nat → Nat → List Nat
  | [],_,_ => []
  | w::ws,n,i =>
    let (a,j) := splitAt w ws n i
    a :: unrank ws (n-a*cost w) j

theorem residual (a w n : Nat) :
    n - (a+1) * cost w = n-cost w-a*cost w := by
  rw [Nat.succ_mul];omega

theorem remainder (w : Nat) (ws : List Nat) (n a : Nat) (fits : a*cost w ≤ n) :
    count (w::ws) (n-a*cost w) ≤ count (w::ws) n := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul] at fits
    have le := ih (n-cost w) (by omega)
    rw [residual]
    exact Nat.le_trans le (by
      have e := recurrence w ws n
      rw [ite_eq_left (by omega : cost w ≤ n)] at e
      omega)

theorem step_skip (w : Nat) (ws : List Nat) (n a : Nat) (fits : (a+1)*cost w ≤ n) :
    skip w ws n (a+1) = count ws n + skip w ws (n-cost w) a := by
  rw [Nat.succ_mul] at fits
  have e := recurrence w ws n
  rw [ite_eq_left (by omega : cost w ≤ n)] at e
  have le := remainder w ws (n-cost w) a (by omega)
  rw [skip,skip,residual]
  omega

theorem bound {ws : List Nat} {n : Nat} {xs : List Nat} (fits : Fits ws n xs) :
    rank ws n xs < count ws n := by
  induction ws generalizing n xs with
  | nil => cases xs <;> simp [rank]
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨ok,valid⟩ := fits
      have sub := Nat.lt_of_lt_of_le (ih valid) (includes w ws _)
      have le := remainder w ws n a ok
      rw [rank,skip]
      omega

end RCompress.Weighted

namespace RCompress.Weighted

variable {w : Nat} {ws : List Nat} {n a j i : Nat}

theorem by_column (ok : a * cost w ≤ n) (small : j < count ws (n - a * cost w)) :
    splitAt w ws n (skip w ws n a + j) = (a,j) := by
  induction a generalizing n with
  | zero =>
    simp only [Nat.zero_mul,Nat.sub_zero] at small
    rw [splitAt]
    simp [skip,Nat.not_le_of_gt small]
  | succ a ih =>
    rw [step_skip w ws n a ok]
    rw [Nat.succ_mul] at ok
    rw [residual] at small
    rw [splitAt,ite_eq_left (by constructor <;> omega),Nat.add_assoc,Nat.add_sub_cancel_left,
      ih (by omega) small]

theorem split_bounds {w : Nat} {ws : List Nat} {n a j i : Nat} (under : i < count (w::ws) n) (got : splitAt w ws n i = (a,j)) :
    a * cost w ≤ n ∧ j < count ws (n - a * cost w) ∧
      skip w ws n a + j = i := by
  rw [splitAt] at got
  split at got
  next selected =>
    obtain ⟨enough,later⟩ := selected
    rw [recurrence,ite_eq_left enough] at under
    obtain ⟨b,r,h⟩ : ∃ b r, splitAt w ws (n-cost w) (i-count ws n) = (b,r) :=
      ⟨_,_,rfl⟩
    rw [h] at got
    cases got
    obtain ⟨limit,le,add⟩ := split_bounds (by omega) h
    have valid : (b+1)*cost w ≤ n := by rw [Nat.succ_mul];omega
    refine ⟨valid,by rw [residual];exact le,?_⟩
    rw [step_skip w ws n b valid]
    omega
  next no =>
    cases got
    have small : j < count ws n := by
      rw [recurrence] at under
      split at under <;> omega
    simp [skip,small]
termination_by n
decreasing_by have := positive w;omega

theorem decode {xs : List Nat} (valid : Fits ws n xs) :
    unrank ws n (rank ws n xs) = xs := by
  induction ws generalizing n xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨ok,rest⟩ := valid
      rw [unrank,rank,by_column ok (bound rest)]
      exact congrArg (a :: ·) (ih rest)

theorem select (under : i < count ws n) :
    Fits ws n (unrank ws n i) ∧ rank ws n (unrank ws n i) = i := by
  induction ws generalizing n i with
  | nil =>
    rw [unit] at under
    exact ⟨trivial,by change 0 = i;omega⟩
  | cons w ws ih =>
    obtain ⟨a,j,h⟩ : ∃ a j, splitAt w ws n i = (a,j) := ⟨_,_,rfl⟩
    obtain ⟨valid,le,eq⟩ := split_bounds under h
    obtain ⟨ok,found⟩ := ih le
    rw [unrank,h]
    exact ⟨⟨valid,ok⟩,by rw [rank,found,eq]⟩

end RCompress.Weighted

namespace RCompress.Weighted

abbrev Valid (ws : List Nat) (n : Nat) := {xs // Fits ws n xs}

def indexing (ws : List Nat) (n : Nat) : Numbering (Valid ws n) where
  count := count ws n
  positive := nonzero ws n
  rank x := rank ws n x.val
  unrank i :=
    let safe := i % count ws n
    ⟨unrank ws n safe,(select (Nat.mod_lt _ (nonzero ws n))).1⟩
  bound x := bound x.property
  decode x := Subtype.ext (by
    simp only [Nat.mod_eq_of_lt (bound x.property),decode x.property])
  encode i hi := by simp only [Nat.mod_eq_of_lt hi,(select hi).2]

theorem minimum (ws : List Nat) (n : Nat) (f : Valid ws n → Nat) (k : Nat)
    (unique : ∀ x y, f x = f y → x = y) (small : ∀ x, f x < k) :
    count ws n ≤ k := (indexing ws n).minimum f unique k small

def grid : List Nat → Nat → List (List Nat)
  | [],n => [cells [] n]
  | w::ws,n =>
    let rest := grid ws n
    step w (rest.headD []) :: rest

theorem first (ws : List Nat) (n : Nat) : (grid ws n).headD [] = cells ws n := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [grid,List.headD_cons,ih,cells]

theorem storage (ws : List Nat) (n : Nat) :
    ((grid ws n).map List.length).sum = (ws.length+1)*(n+1) := by
  induction ws with
  | nil => simp [grid,size]
  | cons w ws ih =>
    have len : (step w (cells ws n)).length = n+1 := size (w::ws) n
    rw [grid,first,List.map_cons,List.sum_cons,len,ih,List.length_cons,
      Nat.succ_mul (ws.length+1),Nat.add_comm]

end RCompress.Weighted

namespace RCompress.Weighted

abbrev Cache := List (Array Nat)

def prepare (ws : List Nat) (n : Nat) : Cache :=
  (grid ws n).map List.toArray

def read (row : Array Nat) (offset : Nat) := row[offset]?.getD 0

/-- Row offsets increase as the available budget decreases. -/
def lookup : Cache → List Nat → Nat → List Nat → Nat
  | row::rows,w::ws,k,a::xs =>
    let next := k+a*cost w
    read row k - read row next + lookup rows ws next xs
  | _,_,_,_ => 0

theorem row_read (ws : List Nat) {N n : Nat} (le : n ≤ N) :
    read (cells ws N).toArray (N-n) = count ws n := by
  rw [read,List.getElem?_toArray,entry _ (by omega),Option.getD_some,
    Nat.sub_sub_self le]

theorem correct {ws xs : List Nat} {N n : Nat} (le : n ≤ N) (ok : Fits ws n xs) :
    lookup (prepare ws N) ws (N-n) xs = rank ws n xs := by
  induction ws generalizing n xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨valid,rest⟩ := ok
      have put : prepare (w::ws) N = (cells (w::ws) N).toArray :: prepare ws N := by
        unfold prepare;rw [grid,first,List.map_cons];rfl
      have next : N-n+a*cost w = N-(n-a*cost w) := by omega
      rw [put,lookup,next,row_read _ le,row_read _ (by omega),ih (by omega) rest]
      rfl

theorem exact {ws xs : List Nat} {n : Nat} (ok : Fits ws n xs) :
    unrank ws n (lookup (prepare ws n) ws 0 xs) = xs := by
  have hit := correct (Nat.le_refl n) ok
  rw [Nat.sub_self] at hit
  rw [hit,decode ok]

theorem arity {ws xs : List Nat} {n : Nat} (ok : Fits ws n xs) :
    xs.length = ws.length := by
  induction ws generalizing n xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs => rw [List.length_cons,List.length_cons,ih ok.2]

def addresses : List Nat → Nat → List Nat → List Nat
  | w::ws,k,a::xs =>
    let next := k+a*cost w
    k :: next :: addresses ws next xs
  | _,_,_ => []

theorem probes {ws xs : List Nat} {k n : Nat} (ok : Fits ws n xs) :
    (addresses ws k xs).length = 2*ws.length ∧
      ∀ i ∈ addresses ws k xs, i ≤ k + n := by
  induction ws generalizing n xs k with
  | nil =>
    cases xs with
    | nil => simp [addresses]
    | cons => contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨h,r⟩ := ok
      obtain ⟨length,small⟩ := ih (k := k+a*cost w) r
      rw [addresses,List.length_cons,List.length_cons,length,List.length_cons]
      constructor
      · omega
      · intro i mem
        rcases List.mem_cons.mp mem with eq|rest
        · omega
        rcases List.mem_cons.mp rest with eq|later
        · omega
        have := small i later
        omega

end RCompress.Weighted

namespace RCompress.Weighted

def locate (row : Array Nat) (w k n i : Nat) : Nat × Nat :=
  let fee := read row k
  if cost w ≤ n ∧ fee ≤ i then
    let (a,j) := locate row w (k+cost w) (n-cost w) (i-fee)
    (a+1,j)
  else (0,i)
termination_by n
decreasing_by have := positive w;omega

theorem locate_eq (ws : List Nat) (w N n i : Nat) (le : n ≤ N) :
    locate (cells ws N).toArray w (N-n) n i = splitAt w ws n i := by
  rw [locate,row_read ws le,splitAt]
  split
  next ok =>
    rw [show N-n+cost w = N-(n-cost w) by omega,locate_eq ws w N _ _ (by omega)]
  next => rfl
termination_by n
decreasing_by have := positive w;omega

def restore : Cache → List Nat → Nat → Nat → Nat → List Nat
  | _::row::rows,w::ws,k,n,i =>
    let (a,j) := locate row w k n i
    a :: restore (row::rows) ws (k+a*cost w) (n-a*cost w) j
  | _,_,_,_,_ => []

theorem full (ws : List Nat) (N : Nat) :
    ∃ rows, prepare ws N = (cells ws N).toArray :: rows := by
  cases ws with
  | nil => exact ⟨[],rfl⟩
  | cons w ws => exact ⟨prepare ws N,by unfold prepare;rw [grid,first,List.map_cons];rfl⟩

theorem restore_eq (ws : List Nat) (N n i : Nat) (le : n ≤ N) (hi : i < count ws n) :
    restore (prepare ws N) ws (N-n) n i = unrank ws n i := by
  induction ws generalizing n i with
  | nil => rfl
  | cons w ws ih =>
    have put : prepare (w::ws) N = (cells (w::ws) N).toArray :: prepare ws N := by
      unfold prepare;rw [grid,first,List.map_cons];rfl
    obtain ⟨rows,next⟩ := full ws N
    obtain ⟨a,j,h⟩ : ∃ a j, splitAt w ws n i = (a,j) := ⟨_,_,rfl⟩
    obtain ⟨bound,limit,_⟩ := split_bounds hi h
    rw [put,next,restore,locate_eq _ _ _ _ _ le,unrank,h,← next]
    dsimp only
    rw [show N-n+a*cost w = N-(n-a*cost w) by omega,ih _ _ (by omega) limit]

theorem roundtrip {ws xs : List Nat} {n : Nat} (ok : Fits ws n xs) :
    let cache := prepare ws n
    restore cache ws 0 n (lookup cache ws 0 xs) = xs := by
  have hit := correct (Nat.le_refl n) ok
  have back := restore_eq ws n n (rank ws n xs) (Nat.le_refl n) (bound ok)
  rw [Nat.sub_self] at hit back
  dsimp only
  rw [hit,back,decode ok]

end RCompress.Weighted

namespace RCompress.Weighted

/-- Enumerate actual coordinate vectors directly, by affordable multiplicity. -/
def enumerate : List Nat → Nat → List (List Nat)
  | [],_ => [[]]
  | w::ws,n =>
    (List.range (n / cost w + 1)).flatMap fun a =>
      (enumerate ws (n-a*cost w)).map (a :: ·)

theorem mem_iff {ws xs : List Nat} {n : Nat} : xs ∈ enumerate ws n ↔ Fits ws n xs := by
  induction ws generalizing xs n with
  | nil => cases xs <;> simp [enumerate,Fits]
  | cons w ws ih =>
    cases xs with
    | nil => simp [enumerate,Fits]
    | cons a xs =>
      simp [enumerate,Fits,ih,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (positive w)]

end RCompress.Weighted
