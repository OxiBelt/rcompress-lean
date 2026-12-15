import RCompress.Experiments.AliasVector
import RCompress.Experiments.DonorBody
import RCompress.Experiments.DonorExamples

namespace RCompress.Deflate.Describe.Equivalence
open Joint RCompress.Deflate.Dynamic

/-- Equal optional prices in each value class. Equality also
    compares which command configurations are impossible. -/
def Same (a b : List Batch) :=
  ∀ (p : Prices) w, total p (group a w) = total p (group b w)

variable {a b : List Batch}

theorem perm (p : Prices) (same : a.Perm b) : total p a = total p b := by
  induction same with
  | nil => rfl
  | cons _ _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons];rw [plus_left_comm]
  | trans _ _ ih hi => exact ih.trans hi

theorem equivalent (same : a.Perm b) : Same a b :=
  fun p w => perm p (same.filter (fun x : Batch => x.value == w))

attribute [local irreducible] heads solveTable

theorem prices (same : Same a b) (r : Nat) : rates a r = rates b r := by
  funext w d
  exact same (model r w d) w

theorem cost (same : Same a b) (r : Nat) (t : Cells) :
    complete a r t = complete b r t := by
  funext h
  unfold Same at same
  simp only [complete,zeros,same]

theorem options_eq (same : Same a b) (r : Nat) : fixed a r = fixed b r := by
  rw [fixed,fixed,prices same,cost same]

theorem design_eq (same : Same a b) : search a = search b := by
  rw [search,search,Joint.options,Joint.options,show fixed a = fixed b from funext (options_eq same)]

end RCompress.Deflate.Describe.Equivalence

namespace RCompress.Deflate.Describe.Equivalence
open RCompress.Deflate.Dynamic

def order (xs : List Nat) := xs.mergeSort (fun x y => decide (x ≤ y))
def label (t : Batch) := 16*t.more+t.value
def fromLabel (x : Nat) : Batch := ⟨x%16,x/16⟩

def key (xs : List Batch) := order (xs.map label)
def mark (b : Books) := key (batches (Joint.input b))

theorem sorted (xs : List Nat) : (order xs).Pairwise (· ≤ ·) := by
  have ok := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (by simp;omega) (by simp;omega) xs
  simpa only [order,decide_eq_true_eq] using ok

theorem ordered {xs ys : List Nat} : order xs = order ys ↔ xs.Perm ys := by
  have a : (order xs).Perm xs := List.mergeSort_perm ..
  have b : (order ys).Perm ys := List.mergeSort_perm ..
  constructor
  · intro eq;rw [eq] at a;exact a.symm.trans b
  · intro same
    exact List.Perm.eq_of_pairwise (le := (· ≤ · : Nat → Nat → Prop))
      (fun _ _ _ _ => Nat.le_antisymm) (sorted xs) (sorted ys) (a.trans (same.trans b.symm))

theorem recovered (xs : List Batch) (bound : Joint.LengthsOK xs) :
    (xs.map label).map fromLabel = xs := by
  rw [List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id xs)
  intro b mem
  have lt := bound b mem
  have low : (16*b.more+b.value)%16 = b.value := by omega
  have hi : (16*b.more+b.value)/16 = b.more := by omega
  simp [fromLabel,label,low,hi]

theorem iff_perm (a b : Books) :
    mark a = mark b ↔ (batches (Joint.input a)).Perm (batches (Joint.input b)) := by
  rw [mark,mark,key,key,ordered]
  constructor
  · intro same
    have eq := same.map fromLabel
    rwa [recovered _ (Joint.in_range a),recovered _ (Joint.in_range b)] at eq
  · intro same;exact same.map _

theorem sound {a b : Books} (same : mark a = mark b) :
    Same (batches (Joint.input a)) (batches (Joint.input b)) :=
  equivalent ((iff_perm a b).mp same)

end RCompress.Deflate.Describe.Equivalence

namespace RCompress.Deflate.Describe.Equivalence
open RCompress.Deflate.Dynamic

variable {a b : Books}

theorem priced (count : CountsOK b) (legal : Legal .complete b.literals b.distances) :
    ∃ x, Joint.design b = some x ∧ (Joint.bitsOf b).length = x.price := by
  obtain ⟨_,_,base⟩ := write_exists count legal
  obtain ⟨v,valid,_⟩ := Joint.from_bits base
  obtain ⟨x,hit,ok,_⟩ := Joint.optimal (Joint.in_range b) v valid
  obtain ⟨z,got,fee⟩ := Joint.to_bits count legal ok
  refine ⟨_,hit,?_⟩
  simp only [Joint.bitsOf,Joint.emit,Joint.design,hit,Option.bind_eq_bind,Option.bind_some,
    got,Option.map_some,Option.getD_some,(prepared got).2.1,fee]

theorem transfer (cnt : CountsOK a) (legal : Legal .complete a.literals a.distances)
    (cnt' : CountsOK b) (legal' : Legal .complete b.literals b.distances)
    (same : Same (batches (Joint.input a)) (batches (Joint.input b))) :
    Joint.design a = Joint.design b ∧ (Joint.bitsOf a).length = (Joint.bitsOf b).length := by
  have equal : Joint.design a = Joint.design b := design_eq same
  obtain ⟨x,xa,xl⟩ := priced cnt legal
  obtain ⟨y,yb,yl⟩ := priced cnt' legal'
  rw [equal,yb] at xa
  cases xa
  exact ⟨equal,xl.trans yl.symm⟩

theorem bound (cnt : CountsOK a) (legal : Legal .complete a.literals a.distances)
    (cnt' : CountsOK b) (legal' : Legal .complete b.literals b.distances)
    (same : mark a = mark b) :
    (Zeros.coder.encode a).length = (Zeros.coder.encode b).length := by
  simp only [Zeros.coder,Zeros.bits_eq cnt,Zeros.bits_eq cnt']
  exact (transfer cnt legal cnt' legal' (sound same)).2

end RCompress.Deflate.Describe.Equivalence

namespace RCompress.Deflate.Describe.Equivalence.Test
open RCompress.Deflate.Dynamic (Books CountsOK Legal)

def simple (i j : Nat) :=
  [2] ++ List.replicate i 0 ++ [2] ++ List.replicate j 0 ++ [2,2]

def a : Books := ⟨simple 1 252,[0],by decide +kernel,by decide⟩
def b : Books := ⟨simple 252 1,[0],by decide +kernel,by decide⟩
def c : Books := ⟨List.replicate 253 0 ++ [2,2,2,2],[0],by decide +kernel,by decide⟩

theorem ready :
    CountsOK a ∧ Legal .complete a.literals a.distances ∧
    CountsOK b ∧ Legal .complete b.literals b.distances ∧
    CountsOK c ∧ Legal .complete c.literals c.distances := by
  unfold CountsOK Legal;decide +kernel

theorem first : batches (Joint.input a) =
    [⟨2,0⟩,⟨0,0⟩,⟨2,0⟩,⟨0,251⟩,⟨2,1⟩,⟨0,0⟩] := by decide +kernel
theorem second : batches (Joint.input b) =
    [⟨2,0⟩,⟨0,251⟩,⟨2,0⟩,⟨0,0⟩,⟨2,1⟩,⟨0,0⟩] := by decide +kernel
theorem third : batches (Joint.input c) = [⟨0,252⟩,⟨2,3⟩,⟨0,0⟩] := by decide +kernel

theorem equal : a.literals ≠ b.literals ∧ mark a = mark b := by
  refine ⟨by decide +kernel,?_⟩
  rw [mark,mark,key,key,ordered,first,second,List.perm_iff_count]
  intro v
  simp only [List.map_cons,List.count_cons];omega

def uniform : Prices := fun i => if i = 16 then 1 else 6

theorem different : a.literals.count 2 = c.literals.count 2 ∧
    a.literals.count 0 = c.literals.count 0 ∧ mark a ≠ mark c ∧
    Joint.total uniform (Joint.group (batches (Joint.input a)) 2) = some 24 ∧
    Joint.total uniform (Joint.group (batches (Joint.input c)) 2) = some 9 := by
  have different : mark a ≠ mark c := by
    intro eq
    have counts := ((iff_perm ..).mp eq).length_eq
    rw [first,third] at counts
    contradiction
  rw [first,third]
  refine ⟨by decide +kernel,by decide +kernel,different,?_⟩
  decide +kernel

end RCompress.Deflate.Describe.Equivalence.Test
