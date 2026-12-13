import RCompress.Algorithms.FlatDispatch
import RCompress.Algorithms.FlatPass
import RCompress.Prefix.Histogram

namespace RCompress.Brotli.Write.Train
open Wire PrefixCode

def Uniform (events : List Nat) := events.all (· == events.headD 0)

def assign (n : Nat) (ws : List Nat) : Option Book :=
  (Run.FlatCost.dispatch n ws).map (fun bits => ⟨bits,word .shorterFirst ws⟩)

def build (depth n : Nat) (events : List Nat) : Option Book :=
  if Uniform events then some (.singleton n (events.headD 0))
  else assign n (learned depth n events)

def cost (b : Book) (events : List Nat) := (events.map (fun s => (b.word s).length)).sum
def price (b : Book) (events : List Nat) := b.bits.length + cost b events

def Source (n : Nat) (events : List Nat) := 0 < n ∧ ∀ i ∈ events, i < n

variable {n depth i : Nat} {xs ws : List Nat} {b : Book}

theorem cost_eq (b : Book) (xs : Bytes) : (emit b xs).length = cost b (symbols xs) := by
  simp [emit,cost,symbols,List.length_flatMap,List.map_map,Function.comp_def]

theorem bill_eq (b : Book) (xs : Bytes) : bookBits b xs = price b (symbols xs) := by
  rw [bookBits,price,cost_eq]

theorem book_ok (size : ws.length ≤ n) (fit : Fits ws 15) (full : used ws 15 = 32768)
    (live : ∀ i ∈ xs, 0 < width ws i) :
    ∃ b, assign n ws = some b ∧ b.Sends n xs ∧ cost b xs = bill ws xs ∧
      Run.BestHeader n ws b.bits ∧ b.bits.length ≤ 38+4*(Run.Aux.trim ws).length := by
  obtain ⟨data,hit,best,same⟩ := Run.FlatCost.optimal size fit full
  obtain ⟨raw,found,_,cap⟩ := Run.optimal_description size fit full
  rw [found,Option.map_some] at same
  have sizeEq := Option.some.inj same
  obtain ⟨c,read,words⟩ := best.1
  refine ⟨⟨data,word .shorterFirst ws⟩,by simp [assign,hit],⟨c,read,?_⟩,?_,best,?_⟩
  · intro i m
    exact ⟨(words i).1.mpr (live i m),(words i).2.symm⟩
  · simp [cost,bill,book_size]
  · exact Nat.le_trans (Nat.le_of_eq sizeEq.symm) cap

theorem height (bound : ∀ s ∈ ws, s ≤ depth) (full : used ws depth = 2^depth)
    (le : depth ≤ n) : used ws n = 2^n := by
  induction n with
  | zero => rwa [show depth = 0 by omega] at full
  | succ k ih =>
    by_cases eq : depth = k+1
    · rwa [← eq]
    have unused : k+1 ∉ ws := fun hit => by have := bound _ hit;omega
    rw [used,List.count_eq_zero_of_not_mem unused,ih (by omega),Nat.pow_succ];omega

theorem training (positive : 0 < depth) (cap : (PM.active (histogram n xs)).length ≤ 2^depth)
    (source : Source n xs)
    (many : Uniform xs ≠ true) :
    let ws := learned depth n xs
    ws.length = n ∧ Fits ws depth ∧ used ws depth = 2^depth ∧
      ∀ s, 0 < width ws s ↔ s ∈ xs := by
  have fit : PM.Sparse (histogram n xs) (learned depth n xs) depth := PM.sparse_ok positive cap
  have live (i : Nat) : 0 < width (learned depth n xs) i ↔ i ∈ xs := by
    rw [fit.support,occurrence]
    exact ⟨And.right,fun h => ⟨source.2 _ h,h⟩⟩
  refine ⟨fit.size.trans (histogram_size ..),fit.fits,?_,live⟩
  rcases fit.shape with full|⟨one,only⟩
  · exact full
  have unique (i) (m : i ∈ xs) :
      Present (learned depth n xs) i 1 ∧ ((learned depth n xs).take i).count 1 = 0 := by
    have pos := (live i).mpr m
    have p := width_spec pos
    have le := of_decide_eq_true (List.all_eq_true.mp one _ (List.mem_of_getElem? p.1))
    rw [show width (learned depth n xs) i = 1 by omega] at p
    exact ⟨p,by have := p.rank_lt;omega⟩
  apply False.elim
  apply many
  apply List.all_eq_true.mpr
  intro i hit
  have first : xs.headD 0 ∈ xs := by cases xs <;> simp_all
  have a := unique i hit
  have b := unique _ first
  exact beq_iff_eq.mpr (a.1.rank_unique (order := .shorterFirst) b.1
    (by rw [numeral,numeral,a.2,b.2]))

theorem mono (source : Source n xs) (same : Uniform xs) :
    (Book.singleton n (xs.headD 0)).Sends n xs ∧ cost (Book.singleton n (xs.headD 0)) xs = 0 := by
  have within : xs.headD 0 < n := by
    cases xs with
    | nil => exact source.1
    | cons x xs => exact source.2 x (List.mem_cons_self ..)
  refine ⟨singleBook within (fun i m => beq_iff_eq.mp (List.all_eq_true.mp same i m)),?_⟩
  simp [cost,Book.singleton,List.map_const']

theorem build_ok (positive : 0 < depth) (room : n ≤ 2^depth) (small : depth ≤ 15)
    (source : Source n xs) :
    ∃ b, build depth n xs = some b ∧ b.Sends n xs ∧
      cost b xs ≤ bill (learned depth n xs) xs ∧ b.bits.length ≤ 38+4*n := by
  rw [build]
  split
  next same =>
    obtain ⟨yes,free⟩ := mono source same
    have bits : (Book.singleton n (xs.headD 0)).bits.length ≤ 38+4*n := by
      rw [Book.singleton,Uniform.leaf_length,alphabetBits]
      have le := Nat.log2_le_self (n-1)
      split <;> omega
    exact ⟨_,rfl,yes,by rw [free];exact Nat.zero_le _,bits⟩
  next varied =>
    have cap : (PM.active (histogram n xs)).length ≤ 2^depth :=
      Nat.le_trans (PM.active_bound _) (by rwa [histogram_size])
    obtain ⟨size,fit,done,live⟩ := training positive cap source varied
    have full := height fit.2 done small
    have fits : Fits (learned depth n xs) 15 := ⟨Nat.le_of_eq full,fun _ m => Nat.le_trans (fit.2 _ m) small⟩
    obtain ⟨b,hit,ok,price,_,cap⟩ := book_ok (Nat.le_of_eq size) fits full (xs := xs)
      (fun i h => (live i).mpr h)
    have := (Run.Aux.trim_ok (learned depth n xs)).2.1
    exact ⟨b,hit,ok,Nat.le_of_eq price,by omega⟩

end RCompress.Brotli.Write.Train
